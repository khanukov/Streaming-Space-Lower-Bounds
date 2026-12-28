"""Fixed-size four-point exchanges on all binary layers, including the center."""
from itertools import product
from math import comb
from random import Random

from regression import deficits


def inputs(m, rng):
    if m <= 6:
        yield from product(range(1 << m), repeat=2)
        return
    # Include every intersection size, even the tails missed by random inputs.
    for h in range(m + 1):
        order = rng.sample(range(m), m)
        a = b = sum(1 << i for i in order[:h])
        for i in order[h:]:
            choice = rng.randrange(3)
            if choice == 1:
                a |= 1 << i
            elif choice == 2:
                b |= 1 << i
        yield a, b
    for _ in range(64):
        yield rng.getrandbits(m), rng.getrandbits(m)


def unchanged(n, d, groups):
    """Check the entire incidence pattern, including between different pairs."""
    assert len({x for group in groups for x in group}) == 4 * len(groups)
    low = {x for p, q, _, _ in groups for x in (p, q)}
    fixed = {x for x in range(1 << n) if x.bit_count() <= d}
    for p, q, v, w in groups:
        assert p.bit_count() == q.bit_count() == d
        assert v.bit_count() == w.bit_count() == d + 1
        assert {x for x in low if x & v == x} == {p}
        assert {x for x in low if x & w == x} == {p, q}
        fixed.remove(p)
        fixed.remove(q)
    return fixed


def fill(fixed, groups, a, b):
    zero = fixed.copy()
    for i, (p, q, v, w) in enumerate(groups):
        zero.add(p if a & (1 << i) else q)
        zero.add(v if b & (1 << i) else w)
    return zero


def check(n, d, rng):
    k = sum(comb(n, j) for j in range(d + 1))
    # Bit zero is the special coordinate. T may use any bit after
    # the first occupied pair, including a final unpaired coordinate.
    groups = []
    for j in range(1, (n + 1) // 2):
        left, right = 1 << (2*j - 1), 1 << (2*j)
        for t in range(0, 1 << n, 2 * right):
            if t.bit_count() == d - 1:
                groups.append((t | left, t | right, t | left | 1, t | left | right))
    m = len(groups)
    assert m == sum(comb(t, d - 1) for t in range(n - 3, -1, -2))
    assert 8 * m >= 4 * comb(n - 2, d) >= comb(n, d)
    fixed = unchanged(n, d, groups)
    central = n == 2*d + 1
    if central:
        mask = (1 << n) - 1
        flipped = [(mask ^ w, mask ^ v, mask ^ q, mask ^ p) for p, q, v, w in groups]
        other_fixed = unchanged(n, d, flipped)

    count = 0
    seen = set()
    for a, b in inputs(m, rng):
        zero = fill(fixed, groups, a, b)
        h = (a & b).bit_count()
        seen.add(h)
        expected = (h, h if central else 0)
        case = (n, d, a, b)
        assert len(zero) == k, case
        if central:
            other = {mask ^ x for x in range(1 << n) if x not in zero}
            assert other == fill(other_fixed, flipped, b, a), case
        # Direct elimination on both evaluation matrices at both degrees.
        assert deficits(n, d, zero) == expected, case
        assert deficits(n, d - 1, zero) == (0, 0), case
        count += 1
    assert seen == set(range(m + 1))
    kind = 'exhaustive' if m <= 6 else 'sampled'
    print(f'n={n}, d={d}, K={k}, m={m}, all h=0..{m}, {kind} pairs={count}')
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('do not disable assertions')
    rng = Random(27122026)
    total = sum(check(n, d, rng) for n in range(3, 11) for d in range(1, (n+1)//2))
    print('Size and both degree-d and degree-(d-1) nullity pairs checked:', total)
