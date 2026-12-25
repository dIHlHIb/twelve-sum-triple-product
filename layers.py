"""Independent depth search with whole layers and surplus outputs."""
from functools import cache
from itertools import combinations
from pathlib import Path
from collections import Counter

P = 53
SHIFT = 192  # input units 2^-192, product and sum units 2^-384


def rn(n):
    """Round a signed integer to P bits, keeping the original scale."""
    k = abs(n).bit_length() - P
    if k <= 0:
        return n
    a = abs(n)
    bias = (1 << (k-1)) - 1 + ((a >> k) & 1)
    z = ((a + bias) >> k) << k
    return -z if n < 0 else z


def word(s):
    a, b = float.fromhex(s).as_integer_ratio()
    t, r = divmod(a << SHIFT, b)
    assert r == 0 and rn(t) == t and float.fromhex(s).hex() == s
    return t


def inputs(line):
    a,b,c,d,e,f = map(word, line.split())
    for x,y in ((a,b),(b,c),(d,e),(e,f)):
        assert rn(x+y) == x
    lead, left, right = a*d, a*e, b*d
    free = rn(lead), lead-rn(lead), rn(b*e)
    locked = []
    for s in (rn(left)+rn(right), left-rn(left)+right-rn(right), rn(a*f)+rn(c*d)):
        locked.extend([rn(s),s-rn(s)])
    assert locked[3] == locked[5] == 0
    assert all(rn(x) == x for x in free + tuple(locked))
    return (a+b+c)*(d+e+f), free, locked


def weak(a,b):
    # 2^54 |b| <= 2^bitlength(a) for nonzero a.
    return not b or (a != 0 and abs(b) << (P+1) <= 1 << abs(a).bit_length())


def accepts(row, target):
    # Missing outputs can be zeros. Weak separation forces magnitude order.
    ordered = sorted(row, key=abs, reverse=True) + [0,0,0]
    for x,y,z in combinations(ordered, 3):
        if (weak(x,y) and weak(y,z) and
                abs(x+y+z-target) << (3*P-7) <= abs(target)):
            return True
    return False


def layers(free, busy, add, nonzero):
    """All matchings of the useful edges of one layer, including empty."""
    edges = []
    for i,j in combinations(range(len(free)),2):
        x,y = free[i], free[j]
        h,l = add(x,y)
        if h == x or h == y:
            continue  # both outputs retained, so only a permutation
        result = tuple(z for z in (h,l) if nonzero(z))
        edges.append(((1 << i) | (1 << j), result))

    def choose(start, mask, outputs):
        remaining = (x for i,x in enumerate(free) if not (mask >> i) & 1)
        yield tuple(sorted((*remaining, *outputs)))
        for k in range(start, len(edges)):
            bits, pair = edges[k]
            if not (mask & bits):
                yield from choose(k+1, mask | bits, outputs + pair)

    yield from choose(0, 0, busy)


def scalar(a,b):
    s = rn(a+b)
    return s, a+b-s


def search(data, depth):
    target, free, busy = zip(*data)
    start = tuple(filter(any, zip(*free)))
    done = tuple(filter(any, zip(*busy)))
    counts = Counter()

    @cache
    def row_possible(i, state, remaining):
        if accepts(state, target[i]):
            return True
        if not remaining:
            return False
        return any(row_possible(i,t,remaining-1)
                   for t in layers(state, (), scalar, bool))

    @cache
    def vector(a,b):
        return tuple(zip(*map(scalar,a,b)))

    @cache
    def visit(state, remaining):
        # Check every row, even on an empty multiset after cancellation.
        for i in range(len(target)):
            row = (col[i] for col in state)
            if not row_possible(i,tuple(sorted(filter(bool,row))),remaining):
                counts['pruned'] += 1
                return False
        counts[remaining] += 1
        if remaining == 0:
            return True
        return any(visit(t,remaining-1) for t in layers(state, (), vector, any))

    result = any(visit(s,depth-1) for s in layers(start,done,vector,any))
    print('layers',depth,'possible',result,'joint',visit.cache_info().currsize,
          'scalar',row_possible.cache_info().currsize,dict(counts))
    return result


def run():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    path = Path(__file__).with_name('paired.txt')
    rows = list(map(inputs, path.read_text().splitlines()))
    assert len(rows) == 8
    assert not search(rows,6)
    assert search(rows,7)


if __name__ == '__main__':
    run()
