"""Run the arithmetic tests, both exclusions and a positive control."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

import arithmetic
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


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O or PYTHONOPTIMIZE")
    arithmetic.run()
    data = probes()
    assert not lower.search(data[:3],11,11)
    assert not lower.search(data,12,6)
    assert lower.search(data,12,7)  # positive control for the relaxed model
    print("PASS")
