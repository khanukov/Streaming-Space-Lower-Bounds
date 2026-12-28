"""Independent finite checks for the field, flag, exchange and error estimates."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import comb, prod
from strengthened import chain, indices, defects, rank


def field_test(q):
    # In GF(4) use the basis 1, t with t^2=t+1. Otherwise q is prime.
    def add(a, b):
        return a ^ b if q == 4 else (a+b) % q

    def mul(a, b):
        if q != 4:
            return a*b % q
        r = (b if a & 1 else 0) ^ ((b << 1) if a & 2 else 0)
        return r ^ (7 if r & 4 else 0)

    base = range(q)
    neg = [next(b for b in base if add(a,b) == 0) for a in base]
    M = [[mul(a,b) for b in base] for a in base]
    assert all(sorted(M[a]) == list(base) for a in range(1,q))

    def dot(a,b):
        x = 0
        for i,j in zip(a,b):
            x = add(x,M[i][j])
        return x

    def rk(x):
        if add(M[x[0]][x[3]],neg[M[x[1]][x[2]]]):
            return 2
        return int(any(x))

    matrices = list(product(base, repeat=4))
    ranks = [rk(x) for x in matrices]
    cnt = Counter(ranks)
    assert cnt[1] == (q*q-1)**2//(q-1)
    assert cnt[2] == (q*q-1)*(q*q-q)
    # For every frequency, count character arguments, so no complex rounding is needed.
    # For GF(4) take the coefficient of t as the nonzero linear functional.
    counts = {}
    for d,t in zip(matrices,ranks):
        values = [Counter() for _ in range(3)]
        for x,z in zip(matrices,ranks):
            a = dot(d,x)
            values[z][a >> 1 if q==4 else a] += 1
        assert values == counts.setdefault(t,values)
        for z,v in enumerate(values):
            if t and z:
                assert len({v[y] for y in range(1,2 if q==4 else q)}) == 1
                assert abs(F(v[0]-v[1],cnt[z])) <= F(8,q)
    # The full/rank-one contrast vanishes at frequency zero.
    assert counts[0][1][0] == cnt[1] and counts[0][2][0] == cnt[2]
    # Exact cancellation through rank one on the toy nodes 0,1,2.
    w = [F(1), F(-q-1,q), F(1,q)]
    for t in (0,1):
        assert sum(w[2-z]*F(v[0]-v[1],cnt[z]) for z,v in enumerate(counts[t])) == 0
    if q>2:
        a = 2
        b = add(1,neg[a])
        assert a and b and add(a,b)==1
        for gap in (1,2):
            for u,v in product(range(2),repeat=2):
                diag = [add(neg[1],add(b if u else 1, a if v else 1))]*gap+[1]*(2-gap)
                assert diag.count(0) == gap*u*v
    # One-sided scalar certificate including negative values in odd characteristic.
    for a,b in product(base,repeat=2):
        cert = sum(((c>>a)^(c>>neg[b])) & 1 for c in range(1<<q))
        assert cert == (1<<(q-1) if add(a,b) else 0)
    print(f'GF({q}) - all {q**4} order-two characters, rank counts and scalar tests passed')


def moments():
    n = 0
    for q,m,delta in product((2,3,4,5,7,9,16,101), (96,103,160), (1,7,64)):
        h=m//4
        nodes=[delta]+list(range(delta+12,delta+12+h))
        w={0:F(1)}
        for j in nodes:
            w[j]=-prod(F(1-q**a,q**j-q**a) for a in nodes if a!=j)
        assert -2<w[delta]<0 and sum(abs(w[j]) for j in nodes[1:])<=F(1,128)
        assert 2*(m+delta-max(nodes))>=m and 96**64<=q**(m*m)
        assert all(sum(v*q**(j*s) for j,v in w.items())==0 for s in range(h+1))
        n+=1
    print('Signed interpolation with the manuscript spacing:',n,'parameter triples')


def flags():
    assignments=0
    for k in (2,3,4,5,6):
        for x,y in ((F(0),F(1)),(F(1,2),F(1,2)),(F(1,4),F(1,2)),(F(1,16),F(3,4))):
            W=(1+k*x)*(1+k*y)
            a,b=x/(2*(1+k*x)),y/(2*(1+k*y))
            prob=[a,b,1-a-b]
            assert W*a*b==x*y/4
            first=second=weighted=direct=F(0)
            for f in product(range(3),repeat=k):
                mass=prod(prob[xi] for xi in f)
                pairs=[(i,j) for i in range(k) for j in range(k) if f[i]==0 and f[j]==1]
                d=len(pairs)
                first+=mass*d
                second+=mass*d*d
                # A signed score depending on both the selected slots and other flags.
                score=sum((-1)**(i+j+sum(f))*F(1+i,2+j+k) for i,j in pairs)
                if d:
                    weighted+=W*mass*d*(score/d)
                direct+=W*mass*score
                assignments+=1
            assert direct==weighted and first==k*(k-1)*a*b
            assert second==first*(1+(k-2)*(a+b)+(k-2)*(k-3)*a*b)
            assert 4*second<=9*first
    print('Uniform pair selection, signed reweighting and second moments:',assignments,'flag patterns')


def weighted_padding():
    # Fix a regular fiber for each payload and compare the entire subprobability
    # law, including collisions, after forgetting the other flags in Section 8.
    classes = ((0,1,2,2), (1,0,0,2), (2,0,1,1), (2,2,1,0))
    x,y = [F(sum(w.count(c) for w in classes),16) for c in (0,1)]
    checked=0
    for rows in ((0,1,2),(2,2,2),(3,0,2,1),(0,1,1,3)):
        k = len(rows)
        W = (1+k*x)*(1+k*y)
        rho = x/(2*(1+k*x)), y/(2*(1+k*y))
        p = [tuple(F(classes[w].count(c),4) for c in (0,1)) for w in rows]
        assert all(a>=x/2 and b>=y/2 for a,b in p)
        # Joint probability that slot i has flag f and padding v.
        def mass(i,f,v):
            t=classes[rows[i]][v]
            z=rho[t]/p[i][t] if t<2 else F(0)
            return ((1-z) if f==2 else (z if t==f else F(0)))/4

        by_pair=Counter()
        for flags in product(range(3),repeat=k):
            pairs=[(i,j) for i,j in product(range(k),repeat=2)
                   if (flags[i],flags[j])==(0,1)]
            if not pairs:
                continue
            choices=[[(v,mass(i,f,v)) for v in range(4) if mass(i,f,v)]
                     for i,f in enumerate(flags)]
            for outcomes in product(*choices):
                pads,probs=zip(*outcomes)
                score=W*len(pairs)*prod(probs)
                for pair in pairs:
                    by_pair[pair,pads]+=score/len(pairs)
        for i,j in product(range(k),repeat=2):
            if i==j:
                continue
            for pads in product(range(4),repeat=k):
                eligible=(classes[rows[i]][pads[i]],classes[rows[j]][pads[j]])==(0,1)
                ref=(x*y/4)*F(1,4**k)/(p[i][0]*p[j][1]) if eligible else F(0)
                assert by_pair[(i,j),pads]==ref
                checked+=1
        assert sum(by_pair.values())==k*(k-1)*x*y/4
    print('Joint law of selected pairs and padding tuples:',checked,'ordered outcomes')


def list_budget():
    # Exact lower-end success rate and abort probability for the list protocol.
    cases=0
    for m,t in product((1,2,5,16,24),(2,4,8,32)):
        d=64*(m+t)
        failure=sum(comb(d,j)*31**(d-j) for j in range(m))
        assert F(failure,32**d)<=2**m*F(63,64)**d<=F(1,2**t)
        cases+=1
    print('Single trial budget for a list of sums:',cases,'exact binomial tails')


def example():
    pairs=chain(5,2)
    strs=[(''.join(str(i+1) for i in indices(x)),''.join(str(i+1) for i in indices(y))) for x,y in pairs]
    assert strs==[('12','123'),('14','124'),('34','134'),('35','345'),('15','135'),('25','125')]
    cols=[x for x,y in pairs[1::2]]
    rows=[y for x,y in pairs[::2]]
    residual=[sum(int(x&y==x)<<i for i,x in enumerate(cols)) for y in rows]
    assert residual==[0,1,2] and rank(residual)==2
    zeros={x for x in range(32) if x.bit_count()<=2}-set(cols)
    assert defects(5,2,zeros|set(rows))==(1,1)
    print('Central exchange with three collisions at d=2: nullities (1,1)')


def appendix():
    # Check the entropy argument's parameter arithmetic, including all floor operations.
    tested=0
    for g in (F(1),F(1,3),F(5,8),F(1,8),F(1,17)):
        for d in (1,2,3,9,13):
            threshold=8192*d/g**3
            for shift in (0,1,2,3,12):
                n=-(-threshold.numerator//threshold.denominator)+shift
                k=n//(4*d)
                assert n-2*k-1>=2*d+1 and g**3*k>=1024
                assert 4*(2*k+1)*(d-1)<=3*n
                # theta >= gamma/16 and gamma-4theta >= gamma/2.
                assert k*g**3/128-4 >= k*g**3/256
                assert comb(n-2*k-1,d-1)*k*k*256*d >= n*comb(n,d)
                tested+=1
    print('Appendix A threshold and binomial constants:',tested,'boundary cases')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    for q in (2,3,4,5):
        field_test(q)
    moments()
    flags()
    weighted_padding()
    list_budget()
    example()
    appendix()
