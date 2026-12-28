"""Exact finite checks for Sections 7 and 8 of the short manuscript."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import ceil


def layout(word, length):
    """Bit i marks that an address lies in chunk i of the base word."""
    masks = [0] * 8
    width, extra = divmod(len(word), length)
    offset = 0
    for i in range(length):
        stop = offset + width + (i < extra)
        for address in word[offset:stop]:
            masks[address] |= 1 << i
        offset = stop
    assert offset == len(word)
    return masks


def conflict_counts():
    points = tuple(range(8))
    # At t=1 only the uniform distinct image pair is needed.
    pairs = list(permutations(points, 2))
    frames = [x for x in permutations(points, 4) if x[0] ^ x[1] ^ x[2] ^ x[3]]
    assert len(frames) == 1344
    words = [(), (0,), (4, 1, 6), points, points + points[::-1],
             (4, 2, 4, 2, 1, 0, 4, 5, 6, 0), points * 3]
    checks = 0
    for word in words:
        q = max(1, max(map(word.count, points)))
        for t, images in [(1, pairs), (2, frames)]:
            F = (q * t)**2
            prior = set(range(len(images)))
            for j in range(7):
                size = F * 2**j
                masks = layout(word, size)
                bad = set()
                for i, img in enumerate(images):
                    a, b = masks[img[0]], masks[img[t]]
                    if t == 2:
                        a |= masks[img[1]]
                        b |= masks[img[3]]
                    if a & b:
                        bad.add(i)
                    else:
                        assert (a | b).bit_count() <= 2*t*q
                assert size * len(bad) <= 2*F*len(images)
                first = prior - bad
                assert size * len(first) <= 4*F*len(images)
                prior &= bad
                checks += len(images)
    print(f'Conflict and first-good-scale checks: {checks} placements across 7 base words')


def weighted_coloring():
    # Two slots share chunks. Exhaust placements into four chunks of all
    # eight addresses. Drop incompatible slots before assigning colors.
    weights = (Q(1, 9), Q(9, 16))
    histograms = {}
    seen = 0
    for pos in product(range(4), repeat=8):
        a, b = [], []
        for i in [0, 4]:
            a.append((1 << pos[i]) | (1 << pos[i+1]))
            b.append((1 << pos[i+2]) | (1 << pos[i+3]))
        good = tuple(i for i in range(2) if not (a[i] & b[i]))
        key = tuple((i, a[i], b[i]) for i in good)
        seen += 1
        if key in histograms:
            continue
        costs = []
        counts = [0, 0]
        for c in range(16):
            retained = [i for i in good if c & a[i] == a[i] and not c & b[i]]
            costs.append(sum((weights[i] for i in retained), Q(0)))
            for i in retained:
                counts[i] += 1
        for i in good:
            assert counts[i] == 2**(4 - (a[i] | b[i]).bit_count())
        total = sum((weights[i] for i in good), Q(0))
        assert sum(costs) == sum(c*w for c, w in zip(counts, weights))
        assert total <= sum(costs) <= 16*max(costs)
        histograms[key] = counts
    print(f'Coloring check: {seen} layouts, {len(histograms)} distinct prescriptions, 16 colorings each')


def constants():
    for t, q, k in product((1, 2), range(1, 11), range(1, 129)):
        gamma = Q(1, k)
        F = t*t*q*q
        L = ceil(4*F/gamma)
        assert 2*Q(F, L) <= gamma/2 and L <= 5*F/gamma
        J = (4*k - 1).bit_length()
        assert 2**(J-1) < 4/gamma <= 2**J
        assert Q(2, 2**J) <= gamma/2
        assert gamma**2 * F / (4*25*L) >= gamma**3 / 500
        assert gamma**2 / (4*4*25*(J+1)**2) == gamma**2 / (400*(J+1)**2)
    assert [(4**t)*t*t*500*27 for t in [1, 2]] == [54000, 864000]
    print('Single-scale and dyadic constants checked at 128 inverse advantages and 10 read limits')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('do not disable assertions')
    conflict_counts()
    weighted_coloring()
    constants()
