"""Exhaustive search on nine persistent wires. No external tables or solver."""
from collections import deque
from functools import lru_cache
from itertools import combinations

P = 53
PAIRS = tuple(combinations(range(9), 2))


def rounded(x):
    """Nearest even on the integer lattice, using floor also for negative x."""
    shift = abs(x).bit_length() - P
    if shift < 1:
        return x
    high = x >> shift
    low = x - (high << shift)
    tie = 1 << (shift - 1)
    return (high + (low > tie or low == tie and high & 1)) << shift


def split(a, b):
    h = rounded(a+b)
    return h, a+b-h


def adjacent(a, b):
    return b == 0 or (a != 0 and (abs(b) << P) <= 1 << (abs(a).bit_length()-1))


def initial(x, y):
    """Scale each factor to integers by a power of two, independently."""
    def normal(t):
        assert len(t) == 3
        m = max(a.denominator for a in t)
        assert m & (m-1) == 0 and all(m % a.denominator == 0 for a in t)
        z = [int(a*m) for a in t]
        assert all(a == rounded(a) for a in z)
        assert all(rounded(a+b) == a and adjacent(a,b) for a,b in zip(z,z[1:]))
        return z, m

    a, mx = normal(x)
    b, my = normal(y)

    def prod(i, j):
        return split(a[i]*b[j], 0)

    lead, error = prod(0,0)
    m, h = prod(0,1)
    n, j = prod(1,0)
    g, k, i = (prod(u, 2-u)[0] for u in range(3))
    wires = (lead,error,k) + split(m,n) + split(h,j) + split(g,i)
    return wires, sum(a)*sum(b), mx*my


def good(state, target):
    """Permit each probe its own arbitrary three output occurrences."""
    # The order is forced by decreasing magnitude except for equal zeros.
    for a,b,c in combinations(sorted(state, key=abs, reverse=True), 3):
        if adjacent(a,b) and adjacent(b,c):
            if abs(target-a-b-c) << (3*P) <= 128*abs(target):
                return True
    return False


def graph(wires, target, budget):
    """BFS through the budget, then backwards from all accepting vertices."""
    root = tuple(sorted(wires))
    states = {root: 0}
    pred = [[]]
    goals = []
    todo = deque([(root,0)])
    while todo:
        s, used = todo.popleft()
        i = states[s]
        if good(s, target):
            goals.append(i)
        if used == budget:
            continue
        for j,k in PAIRS:
            a,b = s[j],s[k]
            h,l = split(a,b)
            # Cross-check this edge with native binary64 on the same scale.
            # These particular probe integers fit the binary64 exponent range.
            x,y = float(a),float(b)
            z = x+y
            v = z-x
            assert x == a and y == b and z == h and (x-(z-v))+(y-v) == l
            if h == a or h == b:
                continue
            t = tuple(sorted(s[:j]+s[j+1:k]+s[k+1:]+(h,l)))
            if t not in states:
                states[t] = len(states)
                todo.append((t, used+1))
                pred.append([])
            pred[states[t]].append(i)
    dist = [budget+1]*len(states)
    todo.extend(goals)
    for i in goals:
        dist[i] = 0
    while todo:
        i = todo.popleft()
        for j in pred[i]:
            if dist[j] > 1+dist[i]:
                dist[j] = 1+dist[i]
                todo.append(j)
    return {s:dist[i] for s,i in states.items()}


def search(rows, size, depth):
    """Memoize sorted multisets of (arrival depth, whole column) pairs."""
    budget = size-3
    graphs = [graph(w,t,budget) for w,t in rows]
    columns = tuple(zip(*(w for w,t in rows)))
    # The unpaired lead, error and middle product are available at depth 0.
    start = tuple(sorted(zip((0,0,0,1,1,1,1,1,1), columns)))

    @lru_cache(None)
    def step(x, y):
        return tuple(zip(*(split(a,b) for a,b in zip(x,y))))

    expanded = [0]*(1+budget)
    seen = set()

    def visit(state, left):
        if (state,left) in seen:
            return False
        levels, values = zip(*state)
        need = 0
        for row, distance in zip(zip(*values), graphs):
            need = max(need, distance[tuple(sorted(row))])
            if need > left:
                return False
        if need == 0:
            return True
        seen.add((state,left))
        expanded[budget-left] += 1
        for i,j in PAIRS:
            # i<j, so j has the later arrival. Use nondecreasing gate depth.
            d = levels[j]+1
            if d > depth or d < levels[-1]:
                continue
            a,b = values[i],values[j]
            x,y = step(a,b)
            if x == a or x == b:
                continue   # the two columns would only be permuted
            rest = state[:i]+state[i+1:j]+state[j+1:]
            if visit(tuple(sorted(rest+((d,x),(d,y)))), left-1):
                return True
        return False

    possible = visit(start,budget)
    print("size <=", size, " depth <=", depth, " feasible on relaxation =", possible)
    print("  expanded by suffix length", expanded, " total", sum(expanded))
    return possible
