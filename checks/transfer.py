"""Small exact controls for the degree-one multipass reduction."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb
from random import Random
from regression import deficits
from averaging import layout


def multiply(v, rows):
    r = 0
    for i, row in enumerate(rows):
        if v >> i & 1:
            r ^= row
    return r


def rank(rows):
    return len({multiply(v, rows) for v in range(1 << len(rows))}).bit_length()-1


def matrices(k):
    return list(product(range(1 << k), repeat=k))


def lift():
    tests = 0
    for k, small in [(2, 1), (3, 2)]:
        all_k = matrices(k)
        all_s = matrices(small)
        right = [q for q in all_k if rank(q) == k]
        left = [p for p in all_s if rank(p) == small]
        top = k-small
        for src in all_s:
            defect = small-rank(src)
            if defect > 1:
                continue
            out = Counter()
            for p, c in product(left, product(range(1 << top), repeat=small)):
                block = tuple(1 << i for i in range(top)) + tuple(
                    b | (multiply(row, src) << top) for b, row in zip(c, p))
                for q in right:
                    out[tuple(multiply(x, q) for x in block)] += 1
                    tests += 1
            full = {z for z in all_k if rank(z) == k-defect}
            allowed = {z for z in full if rank(z[:top]) == top}
            assert set(out) == allowed and len(set(out.values())) == 1
            excluded = Q(len(full)-len(allowed),len(full))
            assert excluded == (Q((1 << top)-1,(1 << k)-1) if defect else 0)
            assert excluded <= Q(1, 1 << small)
    print('Lift: conditional uniformity and excluded mass checked on', tests, 'draws')


def degree_one():
    rng = Random(27312)
    tested = 0
    for k, b in [(1, 2), (2, 2), (3, 3)]:
        n = 1+2*k+b
        # Coordinates s, x, w, v from low to high.
        pad = 1+2*k
        anchors = {0,1} | {1 << (pad+l) for l in range(b)}
        cases = (product(matrices(k), repeat=2) if k <= 2 else
                 ((tuple(rng.randrange(8) for _ in range(3)),
                   tuple(rng.randrange(8) for _ in range(3))) for _ in range(512)))
        for x, y in cases:
            d = tuple(i ^ j for i, j in zip(x, y))
            def row(t,i,w,v):
                return t | (1 << (i+1)) | (w << (1+k)) | (v << pad)
            z = anchors | {row(t,i,w,rng.randrange(1 << b))
                           for t, mat in enumerate([x,y]) for i,w in enumerate(mat)}
            assert len(z) == n+1
            assert deficits(n, 1, z) == (k-rank(d),0)
            tested += 1
    print('Padded affine systems:', tested, 'pairs with both color ranks checked')


def ownership():
    points = tuple(range(8))
    # AGL(3,2) sends an affine plane to every four-point affine plane uniformly.
    planes = {frozenset([x,y,z,x^y^z]) for x,y,z in permutations(points,3)}
    assert len(planes) == 14
    total = 0
    for word in [points,points+points[::-1],(3,7,0,5,6,2,1,4,4,1,0,5)]:
        q = max(map(word.count,points))
        masks = layout(word,4*q*q)
        used = max(masks).bit_length()
        best = Q(0)
        for c in range(1 << used):
            count = [sum((m & c) == m for m in masks),sum(not (m & c) for m in masks)]
            best = max(best, Q(2*count[0]*count[1],64))
        assert best >= Q(1, 2*4**q)
    # Verify the averaging bound for all address class assignments on 8 points.
    for assignment in product(range(3),repeat=8):
        pi = [assignment.count(x) for x in range(3)]
        dist = sum(abs(2*sum(assignment[i] == x for i in plane)-pi[x])
                   for plane in planes for x in range(3))
        assert Q(dist,16*len(planes)) <= Q(3,8)
        total += 1
    for k in range(2,90):
        for rate in [Q(1,8), Q(1,32), Q(1,2)]:
            ell = int(k*rate/2)
            tail = sum(comb(k,n) * rate**n * (1-rate)**(k-n) for n in range(ell))
            assert tail <= 4/(k*rate)
    print('Ownership: 3 schedules and', total, 'class maps, padding and split bounds passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    lift()
    degree_one()
    ownership()
