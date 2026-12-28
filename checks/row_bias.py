"""Exhaustive character and row-conditioning checks for the signed rank bound."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from families import Field


def bias(hist):
    # Each bin counts an argument of the additive character before taking
    # the trace. Equal counts on nonzero field elements make the sum exact:
    # a nontrivial additive character sums to -1 on those elements, also in GF(4).
    assert len(set(hist[1:])) == 1
    return Fraction(hist[0] - hist[1], sum(hist))


def check(q, n):
    f = Field(q)
    rows = list(product(f.F, repeat=n))
    ids = range(len(rows))
    total = q**n - 1

    def dot(b, x):
        z = 0
        for u, v in zip(b, x):
            z = f.a[z][f.m[u][v]]
        return z

    values = [[dot(b, x) for x in rows] for b in rows]
    matrices = list(product(ids, repeat=n))
    ranks = {x: f.rank(rows[i] for i in x) for x in matrices}
    partial = {y: f.rank(rows[i] for i in y) for y in product(ids, repeat=n-1)}

    # Fix all but the first row. Check the two conditional character laws
    # before averaging over the span of the other rows.
    orientations = Counter(partial.values())
    for b in ids[1:]:
        orthogonal = Counter()
        for y, s in partial.items():
            perp = all(values[b][j] == 0 for j in y)
            orthogonal[s] += perp
            inside, outside = [0]*q, [0]*q
            for i in ids:
                r = ranks[(i,)+y]
                assert r in (s, s+1)
                hist = inside if r == s else outside
                hist[values[b][i]] += 1
            assert sum(inside) == q**s
            assert bias(inside) == int(perp)
            assert bias(outside) == Fraction(-int(perp), q**(n-s)-1)
        for s, count in orientations.items():
            assert orthogonal[s]*total == count*(q**(n-s)-1)

    # Enumerate full matrix frequencies independently. For each nonzero
    # frequency use the first row carrying a nonzero coefficient.
    worst = [Fraction(0)]*n
    for freq in matrices[1:]:
        pivot = next(i for i, b in enumerate(freq) if b)
        grouped = defaultdict(lambda: [0]*q)
        by_rank = [[0]*q for _ in range(n+1)]
        for x, r in ranks.items():
            t = 0
            for b, j in zip(freq, x):
                t = f.a[t][values[b][j]]
            s = partial[x[:pivot]+x[pivot+1:]]
            grouped[r, s][t] += 1
            by_rank[r][t] += 1
        for (r, s), hist in grouped.items():
            bound = Fraction(q**(n-s)-1 if r == s else 1, total)
            assert abs(bias(hist)) <= bound
        full = bias(by_rank[n])
        assert abs(full) <= Fraction(1, total)
        for m in range(1, n):
            low = bias(by_rank[m])
            assert abs(low) <= Fraction(q**(n-m)-1, total)
            contrast = abs(full-low)
            assert contrast <= Fraction(q**(n-m), total) <= Fraction(4, 3*q**m)
            worst[m] = max(worst[m], contrast)
    print(f'GF({q}), order {n}, {len(matrices)-1} nonzero frequencies, '
          f'maximum absolute signed biases for m=1..{n-1}: '
          + ', '.join(map(str, worst[1:])))


if __name__ == '__main__':
    for q in (2, 3, 4, 5):
        check(q, 2)
    check(2, 3)
