"""Replay the paired depth certificate in increasing order of proof rank."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from pathlib import Path
import gzip
import json

ROWS = tuple(range(8))
SCALE = 1 << 424


def read_word(token):
    """Decode a normal binary64 literal directly, even on non-binary64 hosts."""
    mantissa, exponent = token.split('p')
    e = int(exponent)
    assert -1022 <= e <= 1023
    lead, digits = mantissa.split('.')
    assert lead in ('0x1', '-0x1') and len(digits) == 13
    assert all(c in '0123456789abcdef' for c in digits)
    return int(lead + digits, 16) * Fraction(2)**(e-52)


@cache
def spacing(x):
    if not x:
        return 0
    n, d = x.as_integer_ratio()
    assert d & (d-1) == 0
    return Fraction(2)**(abs(n).bit_length()-d.bit_length()-52)


@cache
def rounded(x):
    if not x:
        return 0
    step = spacing(x)
    return step * round(x/step)


def two(x):
    h = rounded(x)
    return h, x-h


def prepare(line):
    a,b,c,d,e,f = map(read_word, line.split())
    assert all(rounded(x+y) == x for x,y in ((a,b),(b,c),(d,e),(e,f)))
    free = (*two(a*d), rounded(b*e))
    cross = zip(two(a*e), two(b*d))
    pairs = [two(sum(pair)) for pair in cross]
    pairs.append(two(rounded(a*f)+rounded(c*d)))
    assert pairs[1][1] == pairs[2][1] == 0
    return (a+b+c)*(d+e+f), free, pairs


def verify(lines, table):
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    assert len(lines) == len(ROWS)
    targets, free, pairs = zip(*map(prepare, lines))
    nums, records = table
    values = tuple(Fraction(int(n), SCALE) for n in nums)
    assert all(rounded(x) == x for x in values)
    assert list(values) == sorted(set(values))
    index = {x:i for i,x in enumerate(values)}
    zero = index[0]

    def clean(columns):
        return tuple(sorted(c for c in columns if any(x != zero for x in c)))

    @cache
    def add(i,j):
        return tuple(index[x] for x in two(values[i]+values[j]))

    @cache
    def good(row, ids):
        w = tuple(values[i] for i in ids)
        goal = targets[row]
        if abs(sum(w)-goal) * (1 << 159) > 128*abs(goal):
            return False
        for a,b,c in permutations(w + (0,)*(3-len(w))):
            if abs(b)*2 <= spacing(a) and abs(c)*2 <= spacing(b):
                return True
        return False

    counts = Counter()
    proved = set()

    def require(rows, depth, available, fixed):
        key = rows, depth, clean(available), clean(fixed)
        if key not in proved:
            raise ValueError(f'Missing rejection for {key}')

    # No forward references. Duplicate records cannot justify each other.
    records = sorted(records, key=lambda rec: (len(rec[0]), rec[1], len(rec[2])))
    for rows, depth, available, fixed, reason in records:
        rows = tuple(rows)
        assert all(type(i) is int and i in ROWS for i in rows)
        assert len(rows) == 1 or rows == ROWS
        assert type(depth) is int and 1 <= depth <= 6
        assert type(reason) is int
        for col in available+fixed:
            assert len(col) == len(rows)
            assert all(type(i) is int and 0 <= i < len(values) for i in col)
        f, b = tuple(map(tuple, available)), tuple(map(tuple, fixed))
        assert clean(f) == f and clean(b) == b
        key = rows, depth, f, b
        assert key not in proved
        if reason != -1:
            assert rows == ROWS and reason in ROWS
            require((reason,), depth, [(x[reason],) for x in f],
                    [(x[reason],) for x in b])
            counts['projection'] += 1
        else:
            counts['joint' if rows == ROWS else 'single'] += 1
            if len(f+b) <= 3:
                assert any(not good(row, tuple(c[j] for c in f+b))
                           for j, row in enumerate(rows))
            if len(f) <= 1:
                if depth > 1:
                    require(rows, depth-1, f+b, ())
                    counts['advance'] += 1
            else:
                x, *rest = f
                require(rows, depth, rest, (*b,x))
                counts['idle'] += 1
                for j,y in enumerate(rest):
                    h, l = zip(*map(add, x, y))
                    left = rest[:j] + rest[j+1:]
                    require(rows, depth, left, (*b,h))
                    counts['sum'] += 1
                    if not any(i != zero for i in l):
                        continue  # identical to sum alone
                    if (h,l) in ((x,y),(y,x)):
                        continue  # waiting on both operands suffices
                    require(rows, depth, left, (*b,h,l))
                    counts['two'] += 1
        proved.add(key)

    initial = clean(tuple(index[x] for x in c) for c in zip(*free))
    roots = set()
    for keep in product((1,2), repeat=3):
        taken = [[index[x] for pair,n in zip(row,keep) for x in pair[:n]]
                 for row in pairs]
        locked = clean(zip(*taken))
        require(ROWS, 6, initial, locked)
        roots.add(locked)
    print('certificate:', len(proved), 'records,', len(roots), 'roots,', dict(counts))
    return len(proved), len(roots), counts


def run():
    here = Path(__file__).resolve().parent
    with gzip.open(here/'paired.json.gz', 'rt') as stream:
        table = json.load(stream)
    n, roots, counts = verify((here/'paired.txt').read_text().splitlines(), table)
    assert (n, roots) == (86616, 2)
    assert counts == dict(single=75541, joint=2979, projection=8096,
                          advance=18530, idle=45565, sum=84286, two=12931)


if __name__ == '__main__':
    run()
