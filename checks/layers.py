"""Independent finite checks for the parity construction and the entropy argument."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import log2
from random import Random
from regression import deficits

rng = Random(628107)


def layout(a, k, d):
    n = a + 2*k + 1
    assert a >= 2*d+1
    # Layout is y, s, x, w from most to least significant.
    active = [i for i in range(1 << a) if i.bit_count() == d-1]
    zbits = 2*k+1
    fixed = {x for x in range(1 << n) if
             (x >> zbits).bit_count() < d-1 or
             ((x >> zbits).bit_count() == d and not x % (1 << zbits))}
    for t in active:
        base = t << zbits
        flag = base | 1 << (2*k)
        fixed.update([base, flag])
        fixed.update(flag | 1 << j for j in range(k))

    def default(rows):
        data = [(t << zbits) | (1 << (k+i)) | rows[h*k+i]
                for h, t in enumerate(active) for i in range(k)]
        assert len(set(data)) == len(data) and fixed.isdisjoint(data)
        return fixed.union(data), data

    def query(h, j, u):
        flag = active[h] << zbits | 1 << (2*k)
        return flag | 1 << j, flag | (u << k)

    return n, len(active), default, query


def verify_layers():
    tested = 0
    for a, k, d, trials in [(3, 1, 1, 0), (3, 2, 1, 0), (3, 3, 1, 0),
                             (5, 1, 2, 0), (5, 2, 2, 24), (7, 1, 3, 4)]:
        n, m, base, switch = layout(a, k, d)
        source = (product(range(1 << k), repeat=k*m) if not trials else
                  (tuple(rng.randrange(1 << k) for _ in range(k*m)) for _ in range(trials)))
        for A in source:
            default, _ = base(A)
            assert deficits(n, d, default) == (0, 0)
            for h, j, u in product(range(m), range(k), range(1 << k)):
                remove, add = switch(h, j, u)
                zero = (default - {remove}) | {add}
                assert len(default ^ zero) == (1 if u == 0 else 2)
                bit = sum((u >> i & 1) * (A[h*k+i] >> j & 1) for i in range(k)) % 2
                assert deficits(n, d, zero) == (1-bit, 0), (a, k, d, A, h, j, u)
                if not bit:
                    assert deficits(n, d-1, zero) == (0, 0)
                tested += 1
    print('Data layers: degrees 1, 2, 3, default tables and', tested, 'parity queries passed')


def entropy_check():
    # For each cut, condition on actual data-dependent row locations, the
    # late values and a deliberately lossy prefix state. Measure the exact
    # posterior mass of each parity and the entropy bounds on that posterior.
    n, m, base, switch = layout(3, 3, 1)
    k = 3
    tables = [(A, *base(A)) for A in product(range(8), repeat=3)]
    assertions = 0
    for L in (0, 32, 96, 256, 448, 512):
        order = list(range(1 << n))
        rng.shuffle(order)
        prefix = set(order[:L])
        groups = defaultdict(list)
        for A, default, data in tables:
            early = tuple(i for i, x in enumerate(data) if x in prefix)
            late = tuple(A[i] for i in range(k) if i not in early)
            state = sum(1+3*x for x in default & prefix) % 4
            groups[early, late, state].append(A)
            for j, u in product(range(k), range(1 << k)):
                drop, add = switch(0, j, u)
                true_zero = (default - {drop}) | {add}
                if not ((true_zero ^ default) & prefix):
                    simulated = state + sum(1+3*x for x in true_zero - prefix)
                    assert simulated % 4 == sum(1+3*x for x in true_zero) % 4
        conditional, mean_rows, weighted = 0., 0., Q(0)
        for (early, late, state), group in groups.items():
            e = len(early)
            # For fixed side information all distinct A give distinct early strings.
            assert len({tuple(A[i] for i in early) for A in group}) == len(group)
            prob = Q(len(group), len(tables))
            conditional += float(prob)*log2(len(group))
            mean_rows += float(prob)*e
            for j in range(k):
                masses = Counter(sum((A[i] >> j & 1) << r for r, i in enumerate(early))
                                 for A in group)
                H = sum((v/len(group))*log2(len(group)/v) for v in masses.values())
                bias = [Q(sum(w*(-1)**((v & x).bit_count()) for x,w in masses.items()),
                          len(group)) for v in range(1 << e)]
                b = sum(map(abs, bias)) / (1 << e)
                assert sum(x*x for x in bias)/(1 << e) == sum(Q(w, len(group))**2
                                                              for w in masses.values())
                assert b*b <= Q(max(masses.values()),len(group))
                assert H <= 1+e*(1-b*b)+1e-10
                weighted += prob*e*b*b
                assertions += 1
        assert conditional >= k*mean_rows-m*k-2-1e-10
        assert conditional <= m*k+k*mean_rows-float(weighted)+1e-10
    print('Conditional parity: 6 cuts including both endpoints,', assertions,
          'posterior column laws passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    verify_layers()
    entropy_check()
