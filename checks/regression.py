"""Independent finite checks for the two injections and the local test. Python 3.10+."""
from itertools import product
from random import Random
from math import comb
from functools import lru_cache

rng = Random(27122026)

@lru_cache(None)
def rows(n, d):
    # Direct evaluation, without triangular elimination or duality shortcuts.
    mons = tuple(x for x in range(1<<n) if x.bit_count() <= d)
    return len(mons), tuple(sum(1<<j for j,t in enumerate(mons) if x&t == t)
                            for x in range(1<<n))

def deficits(n, d, zero):
    k, table = rows(n, d)
    pivots = [{}, {}]
    for x, value in enumerate(table):
        piv = pivots[int(x not in zero)]
        while value:
            key = value.bit_length()-1
            if key not in piv:
                piv[key] = value
                break
            value ^= piv[key]
    return tuple(k-len(piv) for piv in pivots)

def construct(n,d):
    # The zero set is built directly from addresses. Both inputs are local.
    if n == 2*d+1:
        labels = [t<<3 for t in range(1<<(n-3)) if t.bit_count()==d-1]
        slots = [(t|1,t|2,t|5,t|3) for t in labels]
        fixed = {x for x in range(1<<n) if x.bit_count()<=d}
        for p,q,v,w in slots:
            fixed.difference_update((p,q))
        def fill(a,b):
            s = fixed.copy()
            for j,(p,q,v,w) in enumerate(slots):
                s.add(p if a>>j&1 else q)
                s.add(v if b>>j&1 else w)
            return s
        assert len(slots)==comb(n-3,d-1)
    else:
        assert n >= 2*d+2
        slots = [(x<<1,(x<<1)|1) for x in range(1<<(n-1)) if x.bit_count()==d]
        fixed = {x for x in range(1<<n) if (x>>1).bit_count()<d}
        def fill(a,b):
            s = fixed.copy()
            for j,(p,q) in enumerate(slots):
                if not (a>>j&1): s.add(p)
                if not (b>>j&1): s.add(q)
            return s
        assert len(slots)==comb(n-1,d)
    flat = [x for block in slots for x in block]
    assert len(set(flat))==len(flat) and not fixed.intersection(flat)
    return len(slots),fill

def linear_shuffle(n):
    b = rng.randrange(1<<n)
    image = [x^b for x in range(1<<n)]
    for _ in range(4*n):
        i,j=rng.sample(range(n),2)
        image = [x ^ (((x>>i)&1)<<j) for x in image]
    assert len(set(image))==len(image)
    return image

def reductions():
    total=0
    for n,d in [(3,1),(4,1),(5,1),(5,2),(6,2),(7,3),(8,3),(9,4),(10,2)]:
        k,fill=construct(n,d)
        exhaustive = k<=10
        count=4**k if exhaustive else 100
        pairs = (product(range(1<<k),repeat=2) if exhaustive else
                 ((rng.getrandbits(k),rng.getrandbits(k)) for _ in range(count)))
        for j,(a,b) in enumerate(pairs):
            z=fill(a,b)
            if j%97==0:
                perm=linear_shuffle(n)
                z={perm[x] for x in z}
            h=(a&b).bit_count()
            target=(h,h if n==2*d+1 else 0)
            assert deficits(n,d,z)==target,(n,d,a,b)
            if h==1: assert deficits(n,d-1,z)==(0,0)
            if n==2*d+1: assert len(z)==1<<(n-1)
        total+=count
        print(f'n={n}, d={d}, coordinates={k}, pairs={count}, '+('all' if exhaustive else 'sample'))
    print('rank pairs checked:',total)

def local():
    # A layer (a,p) is a base and a stop mask. Test all depth-two choices
    # on three-bit addresses, and sample long sequences on larger cubes.
    count=0
    for n in (3,5,7):
        k,rr=rows(n,1)
        def affine(c):
            return sum(1<<x for x,r in enumerate(rr) if (r&c).bit_count()%2)
        if n==3: cases=product(range(1<<k),repeat=4)
        else: cases=([rng.randrange(1<<k) for _ in range(22)] for i in range(100))
        vals=[affine(c) for c in range(1<<k)]
        for codes in cases:
            g=0
            for j in range(0,len(codes),2):
                g=vals[codes[j]] ^ (g & ~vals[codes[j+1]])
            # Arbitrary change of affine coordinates, then restriction.
            indices=list(range(1<<n)) if n==3 else linear_shuffle(n)[:32]
            r=len(indices).bit_length()-1
            zero={x for x,i in enumerate(indices) if not (g>>i&1)}
            assert max(deficits(r,2,zero))>0
            count+=1
    for d in range(1,5):
        n=2*d+1
        assert deficits(n,d,{x for x in range(1<<n) if x.bit_count()<=d})==(0,0)
    # Negative control for unrestricted terminal functions.
    assert deficits(5,2,{x for x in range(32) if x.bit_count()<=2})==(0,0)
    print('mask recurrences checked:',count)
    print('majority and unrestricted-tail controls passed')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('do not disable assertions')
    reductions()
    local()
