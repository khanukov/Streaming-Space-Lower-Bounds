"""Independent finite checks of the two encodings and their transfer.

Use small dimensions for the algebra. Asymptotic inequalities are tested
separately. All calculations, including the variance checks, are exact.
"""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations, permutations
from math import comb, prod
from random import Random


class Field:
    """Prime fields and GF(4) in the basis 1,t with t^2=t+1."""
    def __init__(self,q):
        assert q in (2,3,4,5)
        self.q=q
        self.F=range(q)
        self.a=[[i^j if q==4 else (i+j)%q for j in self.F] for i in self.F]
        self.m=[]
        for i in self.F:
            row=[]
            for j in self.F:
                z=((j if i&1 else 0)^((j<<1) if i&2 else 0))
                row.append((z^7 if z&4 else z) if q==4 else i*j%q)
            self.m.append(row)
        self.neg=[r.index(0) for r in self.a]
        self.inv=[0]+[r.index(1) for r in self.m[1:]]

    def mul(self,values):
        z=1
        for v in values:
            z=self.m[z][v]
        return z

    def rank(self,rows):
        pivots={}
        for v in rows:
            r=list(v)
            for i,x in enumerate(r):
                if not x:
                    continue
                if i not in pivots:
                    pivots[i]=[self.m[self.inv[x]][t] for t in r]
                    break
                mult=self.m[self.neg[x]]
                for j,z in enumerate(pivots[i][i:],i):
                    r[j]=self.a[r[j]][mult[z]]
        return len(pivots)

    def minor(self,rows,cols):
        z=0
        for p in permutations(cols):
            term=self.mul(row[j] for row,j in zip(rows,p))
            if sum(x>y for i,x in enumerate(p) for y in p[i+1:])%2:
                term=self.neg[term]
            z=self.a[z][term]
        return z

    def wedge(self,rows,cols):
        v=[self.minor(rows,c) for c in cols]
        unit=self.inv[next(t for t in v if t)]
        return tuple(self.m[unit][t] for t in v)


def unit(n,i):
    return tuple(int(j==i) for j in range(n))


def indices(n,d,q):
    if n==0:
        yield ()
        return
    for x in range(min(d+1,q)):
        for t in indices(n-1,d-x,q):
            yield (x,)+t


def marker(k,i):
    return (1,)+unit(k,i)


def payloads(f,k,defect,rng):
    # Full and arbitrary defective matrices, including repeated or zero rows.
    left=[unit(k,i) for i in range(k-defect)]
    while len(left)<k:
        left.append(rng.choice(left) if left and rng.randrange(2) else (0,)*k)
    rng.shuffle(left)
    assert k-f.rank(left)==defect
    return left


def affine(f,a,d,k,b,rng):
    n=a+2*k+1+b
    nodes=list(indices(n,d,f.q))
    cols=[[j for j,t in enumerate(u) for _ in range(t)] for u in nodes]
    def rank(points):
        return f.rank([f.mul(row[j] for j in c) for c in cols] for row in points)
    layers=[t for t in indices(a,d-1,f.q) if sum(t)==d-1]
    opposite={tuple(f.q-1-x for x in row[:a])+row[a:] for row in nodes}
    assert rank(opposite)==len(cols)
    for delta in range(k+1):
        chosen=set(nodes)
        for j,t in enumerate(layers):
            for i,w in enumerate(payloads(f,k,delta if j==len(layers)-1 else 0,rng)):
                chosen.remove(t+unit(n-a,i))
                chosen.add(t+w+marker(k,i)+tuple(rng.choices(f.F,k=b)))
        assert len(chosen)==len(cols) and chosen.isdisjoint(opposite)
        assert rank(chosen)==len(cols)-delta
    return k+1


def grassmann(f,a,d,k,b,rng):
    n=a+2*k+1+b
    cols=list(combinations(range(n),d))
    layers=list(combinations(range(a),d-1))
    omitted={t+(a+j,) for t in layers for j in range(k)}
    base={unit(len(cols),i) for i,c in enumerate(cols) if c not in omitted}
    # A pool of actual neighboring subspaces to witness rank in the complement.
    other=set()
    for c in cols:
        for y in set(range(n))-set(c):
            for z in (1,2) if f.q>2 else (1,):
                rows=[unit(n,i) for i in c]
                rows[-1]=tuple(z if j==y else x for j,x in enumerate(rows[-1]))
                other.add(f.wedge(rows,cols))
    for delta in range(k+1):
        chosen=set(base)
        for j,t in enumerate(layers):
            for i,w in enumerate(payloads(f,k,delta if j==0 else 0,rng)):
                raw=[unit(n-b,y) for y in t]+[(0,)*a+w+marker(k,i)]
                rows=[r+tuple(rng.choices(f.F,k=b)) for r in raw]
                chosen.add(f.wedge(rows,cols))
        assert len(chosen)==len(cols)
        assert f.rank(chosen)==len(cols)-delta
        extras=set()
        if f.q==2:
            for c in cols:
                y,z=sorted(set(range(n))-set(c))[:2]
                rows=[unit(n,i) for i in c]
                rows[-1]=tuple(int(x or i in (y,z)) for i,x in enumerate(rows[-1]))
                extras.add(f.wedge(rows,cols))
        assert f.rank((other|extras)-chosen)==len(cols)
    return k+1


def signed_lift(f):
    count=0
    for k in (1,2):
        for flat in product(f.F, repeat=2*k*k):
            A=[flat[i*k:(i+1)*k] for i in range(k)]
            B=[flat[i*k:(i+1)*k] for i in range(k,2*k)]
            D=[unit(k,i)+A[i] for i in range(k)]
            D.extend(unit(k,i)+tuple(f.neg[x] for x in B[i]) for i in range(k))
            assert f.rank(D)==k+f.rank([[f.a[x][y] for x,y in zip(u,v)] for u,v in zip(A,B)])
            count+=1
    return count


def planes():
    # All 20,160 invertible changes of basis of GF(2)^4 acting on all
    # 16 graphs of maps from GF(2)^2 to GF(2)^2, testing five fixed classes.
    def span(x,y):
        return tuple(sorted((x,y,x^y)))
    points=sorted({span(i,j) for i,j in permutations(range(1,16),2)})
    lookup={v:i for i,v in enumerate(points)}
    classes=[{0},set(range(11)),{i for i,p in enumerate(points) if 1 in p},
             set(range(0,35,2)),{i for i,p in enumerate(points) if min(p)<4}]
    samples=Counter()
    for x,y,z,t in permutations(range(1,16),4):
        if z==x^y or t in (x^y,x^z,y^z,x^y^z):
            continue
        add=(0,z,t,z^t)
        fiber=frozenset(lookup[span(x^i,y^j)] for i,j in product(add,repeat=2))
        assert len(fiber)==16
        samples[fiber]+=1
    assert len(points)==35 and sum(samples.values())==20160
    eta=Fraction(sum(not set(p).isdisjoint(points[0]) for p in points),len(points))
    bad=Fraction(1)-Fraction((4-1)*(4-2),16)
    for a in classes:
        pi=Fraction(len(a),len(points))
        dist=[(Fraction(size,20160),Fraction(len(a&f),16)) for f,size in samples.items()]
        assert sum(p*x for p,x in dist)==pi
        assert sum(p*x*x for p,x in dist)<=pi*pi/(1-eta)+pi*bad
    print("Grassmann fibers: 20160 changes of basis, 35 planes, 5 classes")


def estimates():
    count=0
    for q,d in product((2,3,4,5,17,256),(1,2,3,4,7,15)):
        for k in (d,2*d,d+31):
            n=16*d*k
            b=3*k
            bad=1-prod(1-Fraction(q**j,q**b) for j in range(d))
            # Ratio of the numbers of ordered bases with and without
            # the restriction of missing a fixed d-space. Cross-multiply.
            size=q**n
            total=prod(size-q**j for j in range(d))
            disjoint=prod(size-q**(d+j) for j in range(d))
            slack=Fraction(4,q**(2*k))-bad
            assert (total-disjoint)*slack.denominator<=disjoint*slack.numerator
            a=n-5*k-1
            def layer(v,j):
                return sum((-1)**i*comb(v,i)*comb(v+j-i*q-1,v-1)
                           for i in range(j//q+1))
            dim=sum(layer(n,j) for j in range(d+1))
            assert dim<=2*layer(n,d)
            assert 2*layer(a,d-1)>=layer(n,d-1)
            assert 2*comb(a,d-1)>=comb(n,d-1)
            count+=1
    print("Exact intersection and layer-count inequalities:",count,"parameters")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    rng=Random(712905)
    for q in (2,3,4,5):
        f=Field(q)
        g=sum(grassmann(f,*args,rng) for args in ((2,2,2,2),(1,1,2,2),(3,3,1,1)))
        a=sum(affine(f,*args,rng) for args in ((5,2,2,1),(3,1,2,1),(7 if q==2 else 4,3,1,1)))
        print(f"GF({q}): {a} affine and {g} Grassmann rank pairs, {signed_lift(f)} signed lifts")
    planes()
    estimates()
