"""Independent arithmetic checks for the public TW product order. Python 3.9+."""
import math
import random
from collections import Counter
from fractions import Fraction as Q

if hasattr(math, "fma"):
    fma = math.fma
else:
    import ctypes
    import ctypes.util
    fma = ctypes.CDLL(ctypes.util.find_library("m")).fma
    fma.argtypes = (ctypes.c_double,) * 3
    fma.restype = ctypes.c_double

def power(n):
    return Q(2)**n

def half(x, p):
    # For nonzero dyadics the denominator is a power of two.
    if not x:
        return Q(0)
    return power(abs(x.numerator).bit_length() - x.denominator.bit_length() - p)

def nearest(x, p, counts):
    if not x:
        counts["zero"] += 1
        return x
    step = 2 * half(x, p)
    k, a = divmod(abs(x), step)
    if a*2 == step:
        counts["tie up" if k % 2 else "tie down"] += 1
    if a*2 > step or (a*2 == step and k % 2):
        k += 1
    return (-k if x < 0 else k) * step

def adjacent(t, p):
    return all(abs(b) <= half(a, p) for a, b in zip(t, t[1:]))

def trace(x, y, p, counts, native=False, quick=False):
    # Exact dyadic oracle or machine operations. Record even unused errors.
    log = {}
    rn = (lambda x: x) if native else (lambda x: nearest(x, p, counts))

    def prod(i, j):
        a, b = x[i], y[j]
        h = rn(a*b)
        if i+j < 2:
            l = fma(a, b, -h) if native else a*b-h
            log[i, j] = h, l
            return h, l
        log[i, j] = h
        return h

    def gate(key, a, b, keep=True, fast=False):
        s = rn(a+b)
        if not keep:
            log[key] = s
            return s
        if native:
            if fast and quick and (key != "v" or quick == "all"):
                e = b - (s-a)
            else:
                v = s-a
                e = (a-(s-v)) + (b-v)
        else:
            e = a+b-s
            if a and a == -b:
                counts["cancellation"] += 1
            if a and b and fast and abs(a) < abs(b):
                counts["reversed"] += 1
            assert rn(e) == e
            if fast:
                if key != "v":
                    assert not a or abs(a) >= abs(b)
                assert rn(b-rn(s-a)) == e
        log[key] = s, e
        return s, e

    P, e = prod(0, 0)
    m, h = prod(0, 1)
    n, j = prod(1, 0)
    C, D = gate("C", m, n)
    E = gate("E", h, j, False)
    G = gate("G", prod(0, 2), prod(2, 0), False)
    B, F = gate("B", e, C)
    J = gate("J", G, prod(1, 1), False)
    A, b = gate("A", P, B, fast=True)
    K = gate("K", F, D, False)
    L = gate("L", E, J, False)
    c = gate("c", K, L, False)
    v, w = gate("v", b, c, fast=True)
    z, r = gate("z", A, v, fast=True)
    s, t = gate("s", r, w, fast=True)
    if not native:
        counts["neighbor" if A != z else "stationary"] += 1
        if A != z and abs(v) == abs(r):
            counts["moved tie"] += 1
        if A != z and abs(A-z) == half(A, p):
            counts["short step"] += 1
    return (z, s, t), log

def check(x, y, p, counts):
    x, y = tuple(map(Q, x)), tuple(map(Q, y))
    assert all(nearest(t, p, counts) == t for t in x+y)
    assert adjacent(x, p) and adjacent(y, p)
    z, tr = trace(x, y, p, counts)
    total = sum(x)*sum(y)
    nine = sum(sum(tr[i, j]) if i+j < 2 else tr[i, j]
               for i in range(3) for j in range(3-i))
    assert adjacent(z, p)
    assert all(nearest(a+b, p, counts) == a for a,b in zip(z, z[1:]))
    for target in (nine, total):
        assert abs(sum(z)-target) <= 36*power(-3*p)*min(abs(total), abs(z[0]))
    if p == 53:
        a, b = tuple(map(float, x)), tuple(map(float, y))
        assert trace(a, b, p, counts, True) == (z, tr)
        assert trace(a, b, p, counts, True, True) == (z, tr)
        assert trace(a, b, p, counts, True, "all") == (z, tr)
        assert trace(b, a, p, counts, True, True)[0] == z
        assert float(z[0]) + float(z[1]) == z[0]
        counts["native"] += 1

def tests(p):
    u = power(-p)
    for a in (0, 1, -1, 1+2*u, 2-2*u):
        for c in (0, -u*u, u*u):
            yield (a, u if a else 0, c if a else 0), (1, -u, 0)
            yield (1, u, c), (a, 0, 0)
    # Strong inputs with a reversed exponent order at the middle call.
    x, y = (Q(1), -u/2, -u*u/2), (Q(1), u/2-u*u/2, -u*u*(1-u)/4)
    assert all(nearest(a+b, p, Counter()) == a for t in (x,y) for a,b in zip(t,t[1:]))
    _, log = trace(x, y, p, Counter())
    assert (log["A"][1],log["c"]) == (-u*u/2,-u*u)
    yield x, y
    yield (1, u, -u*u), (1, -u+u*u, -u*u/2)
    yield (1, -u, 0), (1, -u*u, 0)
    yield (1, -u, u*u), (1, -u*u, -u**3)
    yield (1, u, u*u), (1, u*u, u**3)
    yield (1, -u, u*u), (1, u*u/2, 0)
    yield (1, -u/2, -u*u/2), (1, -u*u/2, 0)
    yield (1, power(-360), -power(-690)), (1, u, u*u)
    yield (1, power(-800), power(-920)), (1, 0, 0)
    rng = random.Random(440)
    def operand():
        a = power(rng.randrange(-40, 41))
        out = []
        for _ in range(3):
            n = rng.choice((2**(p-1), 2**p-1, rng.randrange(2**(p-1), 2**p)))
            term = rng.choice((-1, 1)) * n * a * 2*u
            out.append(term)
            a = half(term, p) * rng.choice((Q(1, 2), Q(1, 4), power(-rng.randrange(1, 71))))
        return tuple(out)
    # Tie that moves from the odd high word to its even neighbor.
    yield (1+2*u, u-u*u, u*u/2), (1, 0, 0)
    for _ in range(180):
        yield operand(), operand()

def constants():
    u = Q(1, 256)
    r = 1 + u
    C = 2*r*r
    D, F = 2*r, 1+C
    E, G = 2*r, 2*r*r
    J = r*(G+r)
    K, L = r*(F+D), r*(E+J)
    c = r*(K+L)
    limits = (21, 32, 21, 31, 21, 21, 32, 53, 54, 110)
    assert all(10*x <= y for x,y in zip((C,r*(1+C),D,F,E,G,J,K,L,c), limits))
    assert 2 + 2*r + G+r + F+D + E+J + K+L + 3 + 2+u < 34
    a = (1-u)*(1-Q(42, 10)*u)
    assert min(a*(1-u)*(1-Q(12, 10)*u), (1-u-u*u)**2) > Q(95,100)
    assert 11*u <= a/20 and 22*u < Q(1,9)

def run():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    constants()
    for p in (8, 11, 24, 53, 113):
        counts = Counter()
        for i, (x, y) in enumerate(tests(p), 1):
            check(x, y, p, counts)
        assert all(counts[k] for k in ("zero", "tie up", "tie down", "cancellation",
                                       "reversed", "neighbor", "stationary", "short step", "moved tie"))
        print("p = %3d   %d cases   %d high moves (%d on ties)   %d native"
              % (p, i, counts["neighbor"], counts["moved tie"], counts["native"]))
    # Binary64 counterexample if underflow in TwoProd is allowed.
    a, b = (1.0+2.0**-52)*2.0**-1022, 1.0+2.0**-52
    assert Q(a)*Q(b)-Q(a*b) == power(-1126) and fma(a,b,-a*b) == 0

if __name__ == "__main__":
    run()
