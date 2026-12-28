"""Finite checks of the Grassmann construction with suffix-restricted pivots.

The small examples test the algebra, including d > k.  The separate counting
checks use n = 16dk.  Run with python3 -B checks/suffix.py from the repository.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random

from families import Field, marker, unit


def admissible(a, t):
    return all(3*sum(j >= start for j in t) <= a-start for start in range(a))


def supports(a, t, b):
    """Allowed coordinates of the extra vectors, omitting data and markers."""
    pad = tuple(range(a, a+b))
    return [tuple(j for j in range(i+1, a) if j not in t)+pad for i in t]+[pad]


def counts():
    for m in range(6):
        for a in range(3*m, 3*m+6):
            for t in combinations(range(a), m):
                good = admissible(a, t)
                spaces = supports(a, t, 0)
                assert good == all(len(s) >= 2*(m-h) for h, s in enumerate(spaces))
                assert good == all(t[-r] < a-(3*r-1) for r in range(1, m+1))
    for k, d in product((3, 4, 7, 65536), (1, 2, 3, 4, 9, 64)):
        n, m = 16*d*k, d-1
        a = n-5*k-1
        excluded = sum(comb(3*r-1, r)*comb(a-r, m-r) for r in range(1, m+1))
        assert 2*excluded <= comb(a, m)
        assert 4*(comb(a, m)-excluded) >= comb(n, m)
    print("Suffix criterion: all sets of size m <= 5 on 3m to 3m+5 points")
    print("Retained layer lower bound: 24 parameter pairs")


def recover(f, rows, a, k, rng):
    """Change the input basis, then use the first group and marker pivot only."""
    v = list(rows)
    for _ in range(2*len(rows)):
        if len(v) > 1:
            i, j = rng.sample(range(len(v)), 2)
            c = rng.choice(f.F)
            v[i] = tuple(f.a[x][f.m[c][y]] for x, y in zip(v[i], v[j]))
        rng.shuffle(v)
    pivots = []
    for j in (*range(a), a+k):
        h = len(pivots)
        p = next((i for i in range(h, len(v)) if v[i][j]), None)
        if p is None:
            continue
        pivots.append(j)
        v[p], v[h] = v[h], v[p]
        scale = f.m[f.inv[v[h][j]]]
        v[h] = tuple(scale[x] for x in v[h])
        for i in range(len(v)):
            if i != h and v[i][j]:
                sub = f.m[f.neg[v[i][j]]]
                v[i] = tuple(f.a[x][sub[y]] for x, y in zip(v[i], v[h]))
    assert pivots[-1] == a+k and v == rows
    return tuple(pivots[:-1]), v[-1][a+k+1:a+2*k+1].index(1), v[-1][a:a+k]


def projected_ranks(f, d, a, k, rng):
    b = 3*k
    layers = [t for t in combinations(range(a), d-1) if admissible(a, t)]
    cols = [t+(a+j,) for t in layers for j in range(k)]
    cases = 0
    for bad in sorted({0, len(layers)//2, len(layers)-1}):
        for delta in range(k+1):
            matrix = []
            for r, t in enumerate(layers):
                while True:
                    block = [tuple(rng.choices(f.F, k=k)) for _ in range(k)]
                    if f.rank(block) == (k-delta if r == bad else k):
                        break
                for i, w in enumerate(block):
                    rows = []
                    for h, s in enumerate(supports(a, t, b)):
                        z = [0]*(a+b)
                        for j in s:
                            z[j] = rng.choice(f.F)
                        if h < d-1:
                            z[t[h]] = 1
                            mid = (0,)*(2*k+1)
                        else:
                            mid = w+marker(k, i)
                        rows.append(tuple(z[:a])+mid+tuple(z[a:]))
                    assert recover(f, rows, a, k, rng) == (t, i, w)
                    row = [f.minor(rows, c) for c in cols]
                    assert not any(row[:r*k]) and tuple(row[r*k:r*k+k]) == w
                    matrix.append(row)
            assert f.rank(matrix) == len(cols)-delta
            cases += 1
    return cases


def intersections(q, a, t):
    """Count all differences of two independent graphs, which are uniform."""
    f, b, d = Field(q), 3, len(t)+1  # k = 1
    assert admissible(a, t)
    spaces = supports(a, t, b)
    odds = [Fraction(q**(d-1-h), q**len(s)) for h, s in enumerate(spaces)]
    bad = total = 0
    graphs = []
    for flat in product(f.F, repeat=sum(map(len, spaces))):
        it = iter(flat)
        v = [tuple(next(it) if j in s else 0 for j in range(a+b)) for s in spaces]
        bad += f.rank(v) < d
        total += 1
        if (q, d) == (2, 2):
            graphs.append([unit(d, h)+row for h, row in enumerate(v)])
    if graphs:
        # Directly enumerate the ordered pairs as a check of the difference law.
        pairs = sum(f.rank(x+y) < 2*d for x, y in product(graphs, repeat=2))
        assert pairs == total*bad
        print(f"Direct intersection count: {pairs}/{total**2} ordered graph pairs")
    prob = Fraction(bad, total)
    assert prob == 1-prod(1-x for x in odds)
    assert prob <= sum(odds) <= Fraction(2, q**b) <= Fraction(1, q**2)
    print(f"GF({q}), d={d}, pivots {t}: {bad}/{total} noninjective differences")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    counts()
    rng = Random(136959)
    for q in (2, 3, 4, 5):
        f = Field(q)
        cases = sum(projected_ranks(f, d, a, k, rng)
                    for d, a in ((1, 2), (2, 5), (3, 7), (4, 9)) for k in (1, 2))
        print(f"GF({q}): {cases} projected rank and pivot recovery checks")
    for q, a, t in ((2, 3, (0,)), (3, 3, (0,)), (4, 3, (0,)), (2, 6, (0, 3))):
        intersections(q, a, t)
