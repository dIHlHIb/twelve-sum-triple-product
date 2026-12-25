"""Run all arithmetic tests, lower bounds and positive controls."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

import arithmetic
import certificate
import layers
import lower


def probes():
    rows = []
    counts = Counter()
    for name, length in [("inputs.txt",3), ("depth.txt",5)]:
        lines = Path(__file__).with_name(name).read_text().splitlines()
        assert len(lines) == length
        for line in lines:
            tokens = line.split()
            f = [float.fromhex(t) for t in tokens]
            assert [t.hex() for t in f] == tokens
            x,y = tuple(map(Q,f[:3])), tuple(map(Q,f[3:]))
            arithmetic.check(x,y,53,counts)
            wires, target, scale = lower.initial(x,y)
            assert Q(target,scale) == sum(x)*sum(y)
            # Check all nine starting columns including the two unused errors.
            _, tr = arithmetic.trace(f[:3], f[3:], 53, counts, True, True)
            e = Q(tr[0,1][1])+Q(tr[1,0][1])-Q(tr["E"])
            g = Q(tr[0,2])+Q(tr[2,0])-Q(tr["G"])
            front = tr[0,0]+(tr[1,1],)+tr["C"]+(tr["E"],e,tr["G"],g)
            assert tuple(Q(a,scale) for a in wires) == front
            rows.append((wires,target))
    print("Validated", len(rows), "strongly adjacent binary64 probes")
    return rows


def consistency():
    """Check the new probes with all three arithmetic implementations."""
    counts = Counter()
    rows = Path(__file__).with_name("paired.txt").read_text().splitlines()
    assert len(rows) == 8
    scale = 1 << (2*layers.SHIFT)
    for line in rows:
        x0,x1,x2,y0,y1,y2 = map(certificate.read_word, line.split())
        x, y = (x0,x1,x2), (y0,y1,y2)
        arithmetic.check(x,y,53,counts)
        w,t,s = lower.initial(x,y)
        goal,free,pairs = certificate.prepare(line)
        n,f,b = layers.inputs(line)
        assert Q(n,scale) == goal == Q(t,s)
        assert tuple(Q(z,scale) for z in (*f,*b)) == tuple(Q(z,s) for z in w)
        assert tuple(Q(z,s) for z in w) == free + sum(pairs, ())

    # The two adjacency conventions differ at a binade boundary.
    a,b = 1 << 54, -2
    assert layers.weak(a,b) and layers.rn(a+b) != a
    assert not layers.weak(0,1) and layers.weak(0,0)
    assert layers.rn(a-1) == a and layers.rn(a+2) == a
    assert layers.rn(-a-6) == -a-8
    # Exact cancellation must be able to remove both columns.
    assert set(layers.layers((-1,1), (), layers.scalar, bool)) == {(-1,1), ()}
    print("Paired probes and boundary tests agree")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O or PYTHONOPTIMIZE")
    arithmetic.run()
    data = probes()
    assert not lower.search(data[:3],11,11)
    assert not lower.search(data,12,6)
    assert lower.search(data,12,7)  # positive control for the relaxed model
    consistency()
    layers.run()
    certificate.run()
    print("PASS")
