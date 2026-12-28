"""Finite checks for the rank and exchange theorems. Standard Python >= 3.10, no dependencies."""
from itertools import product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q
from math import comb
from random import Random

rng = Random(645409)
def wt(x): return x.bit_count()
def dot(x, y): return wt(x & y) % 2
def bit(x, i): return (x >> i) & 1
def indices(x):
    while x:
        y = x & -x
        yield y.bit_length()-1
        x ^= y

def lin(x, rows):
    y = 0
    for i in indices(x):
        y ^= rows[i]
    return y

def rank(rows):
    piv = {}
    for z in rows:
        while z:
            j = z.bit_length()-1
            if j in piv:
                z ^= piv[j]
            else:
                piv[j] = z
                break
    return len(piv)

@lru_cache(None)
def ev(n, d):
    col = [s for s in range(1 << n) if wt(s) <= d]
    return len(col), [sum((1<<i) for i,s in enumerate(col) if s & x == s)
                      for x in range(1<<n)]

def defects(n,d,zero):
    K,rows = ev(n,d)
    return (K-rank(rows[x] for x in zero),
            K-rank(row for x,row in enumerate(rows) if x not in zero))

def chain(n, d):
    """(d,d+1)-pairs in a lower triangular order, with unit subdiagonal."""
    if d == 0 or d == n-1:
        return [((1<<d)-1, (1<<(d+1))-1)]
    ls, rs = chain(n-1, d), chain(n-1, d-1)
    flag = 1<<(n-1)
    def ordering(mask):
        return sorted(range(n-1), key=lambda j: (bit(mask,j),j))
    perm = dict(zip(ordering(rs[0][1]), ordering(ls[-1][0])))
    def convert(x): return flag + sum(1<<perm[j] for j in indices(x))
    return ls + [(convert(e),convert(f)) for e,f in rs]

def central():
    for d in range(1,8):
        n = 2*d+1
        pairs = chain(n,d)
        assert len(pairs) == comb(2*d,d)
        assert all(len(set(v)) == len(v) for v in zip(*pairs))
        for i,(e,f) in enumerate(pairs):
            assert wt(e)==d and wt(f)==d+1 and e&f==e
            assert not i or pairs[i-1][0]&f==pairs[i-1][0]
            assert all(z&f!=z for z,_ in pairs[i+1:])
        m = len(pairs)//2
        count = 0
        if d <= 5:
            fixed = {x for x in range(1<<n) if wt(x)<=d} - {e for e,f in pairs}
            def inputs():
                if d<=3:
                    for a,b in product(range(1<<m), repeat=2):
                        if wt(a&b)<=1: yield a,b
                else:
                    for i in range(m):
                        a = rng.getrandbits(m) & ~(1<<i)
                        b = rng.getrandbits(m) & ~a & ~(1<<i)
                        yield a,b
                        yield a|(1<<i), b|(1<<i)
            for a,b in inputs():
                h = wt(a&b)
                zero = fixed.copy()
                for j in range(m):
                    p,v = pairs[2*j]
                    q,w = pairs[2*j+1]
                    zero.update((p if bit(a,j) else q, v if bit(b,j) else w))
                assert len(zero)*2 == 1<<n
                assert defects(n,d,zero) == (h,h)
                count += 1
        print(f'central n={n:2}, groups={m:4}, chain checked, both-rank tests={count}', flush=True)
    num = 0
    for d in range(1,6):
        n=2*d+1
        for e in range(1<<n):
            if wt(e)>d: continue
            for f in range(1<<n):
                if wt(f)<=d: continue
                c,r = d-wt(e),wt(f)-d-1
                val = 0 if e&~f else sum(comb(wt(f)-wt(e),s) for s in range(c+1)) % 2
                assert val == (e & ~f == 0 and c&r==0)
                # Group disjoint dummy coordinates of sizes 1,2,4,... .
                def dummy(y):
                    return sum(((1<< (1<<i))-1) << ((1<<i)-1) for i in indices(y))
                A=e | (dummy(c)<<n)
                B=((1<<n)-1-f) | (dummy(r)<<n)
                assert wt(A)==wt(B)==d and val==(A&B==0)
                num += 1
    print('exchange coefficients and dummy-set equivalences:',num,flush=True)

def border(poly,B,w,v,a):
    # det(I+tB) in low-to-high order, as a bit string
    u = w
    factor = 1 | (a<<1)
    for j in range(len(B)):
        factor ^= dot(u,v) << (j+2)
        u = lin(u,B)
    return lin(factor, [poly<<i for i in range(len(B)+2)]) & ((1<<(len(B)+2))-1)

def advance(rows,piv,poly,z):
    # The checker materializes small submatrices. The algorithm only needs entry access.
    def restrict(row): return sum(bit(row,p)<<j for j,p in enumerate(piv))
    B = [restrict(x) for x in rows]
    w = restrict(z)
    coeff = 0
    for j in range(len(B)):
        coeff = lin(coeff,B) ^ (w if bit(poly,j) else 0)
    assert lin(coeff,B)==w
    res = z ^ lin(coeff,rows)
    if not res: return poly
    c = next(indices(res))
    assert c not in piv
    v = sum(bit(x,c)<<j for j,x in enumerate(rows))
    P = border(poly,B,w,v,bit(z,c))
    rows.append(z)
    piv.append(c)
    assert bit(P,len(rows)) and rank(map(restrict,rows))==len(rows)
    return P

def poly_det(B):
    # Independent expansion by principal minors using Gaussian elimination.
    result = 0
    for subset in range(1<<len(B)):
        if rank(B[i] & subset for i in indices(subset))==wt(subset):
            result ^= 1<<wt(subset)
    return result

def upper():
    count = 0
    for k in range(1,5):
        for B in product(range(1<<k), repeat=k):
            p = 1
            for i in range(k):
                p = border(p,[z & ((1<<i)-1) for z in B[:i]],B[i] & ((1<<i)-1),
                           sum(bit(z,i)<<j for j,z in enumerate(B[:i])),bit(B[i],i))
            assert p==poly_det(B)
            count += 1
    print('square matrices, all orders 1 to 4:',count, flush=True)
    count = 0
    for k in range(1,13):
        for _ in range(100):
            rows,piv,p,seen = [],[],1,[]
            for _ in range(3*k):
                z = rng.getrandbits(k)
                seen.append(z)
                p=advance(rows,piv,p,z)
                assert len(rows)==rank(seen)
                count+=1
    print('basis updates compared with elimination:',count, flush=True)

def signed_weights(delta,h,jump):
    nodes = [delta] + list(range(delta+jump,delta+jump+h))
    w = {0: Q(1)}
    for i in nodes:
        w[i] = Q(-1)
        for j in nodes:
            if i!=j:
                w[i] *= Q(1-2**j,2**i-2**j)
    for s in range(h+1):
        assert sum(a*(1<<(s*j)) for j,a in w.items())==0
    return w

def fourier():
    # Use small jumps only to test exact low-rank Fourier cancellation on tiny matrices.
    for k,h in [(2,0),(3,1),(4,2)]:
        size=1<<(k*k)
        defect = [k-rank((v>>(k*i))&((1<<k)-1) for i in range(k)) for v in range(size)]
        freq_count = Counter(defect)
        w = signed_weights(1,h,1)
        den = 1
        for c,a in w.items():
            den *= a.denominator*freq_count[c]
        spec = [int(w.get(c,0)*den/freq_count[c]) if c in w else 0 for c in defect]
        for j in range(k*k):
            mask=1<<j
            for i in range(size):
                if i&mask: continue
                x,y=spec[i],spec[i+mask]
                spec[i],spec[i+mask]=x+y,x-y
        by_rank = {}
        for value,c in zip(spec,defect):
            r=k-c
            assert value == by_rank.setdefault(r,value)
            if r<=h: assert value==0
        assert max(map(abs,spec))>0
        print(f'Fourier order {k}: all {size} coefficients, vanish up to rank {h}',flush=True)
    for k in (97,101,127,128,151,192):
        for gap in range(1,k-96+1):
            m=k-gap
            w = signed_weights(gap,m//4,12)
            assert min(k-j for j in w)*2>=m and -2<w[gap]<0
            assert sum(abs(v) for j,v in w.items() if j not in (0,gap))<=Q(1,128)
            assert 96**64<=2**(m*m)
            assert (m*m//64-1)*128-5*256>=m*m
    print('signed moments and tail, 6 orders and all smaller ranks >= 96 there',flush=True)

def padded():
    """No tag is required for an individual row. Test even coincident entries."""
    count = duplicates = 0
    for d,a,k,b,reps in [(1,3,1,2,64),(2,5,1,2,160),(2,5,2,4,40),
                         (3,7,1,2,32),(3,7,2,2,12)]:
        n=a+k+b
        for it in range(reps):
            zeros=set()
            total=0
            for y in range(1<<a):
                if wt(y)<=d-2:
                    zeros.update(y+(z<<a) for z in range(1<<(n-a)))
                if wt(y)==d:
                    zeros.add(y)
                if wt(y)!=d-1: continue
                zeros.add(y)
                zeros.update(y+(1<<(a+k+i)) for i in range(b))
                D=[]
                for i in range(k):
                    u=rng.getrandbits(k)
                    v=rng.getrandbits(b)
                    if it % 13 == 0: u=v=0
                    D.append(u)
                    address = y+(u<<a)+(v<<(a+k))
                    duplicates += address in zeros
                    zeros.add(address)
                total+=k-rank(D)
            assert defects(n,d,zeros)==(total,0)
            assert defects(n,d-1,zeros)==(0,0)
            count+=1
    print('padded layers, both colors and lower degree:',count,'duplicate locations:',duplicates,flush=True)

def matrices(n):
    return list(product(range(1<<n),repeat=n))

def left_kernel(mat):
    return tuple(v for v in range(1<<len(mat)) if not lin(v,mat))

def lift():
    # Check the left-kernel law before Q. Right GL orbits are tested separately.
    for k,l in [(2,1),(3,1),(4,2),(5,2)]:
        top=k-2*l
        left=[P for P in matrices(l) if rank(P)==l]
        calls=0
        legal={}
        # Enumerate all possible relation spaces by bases, independent of the lift.
        for d in range(l+1):
            spaces=set()
            for basis in product(range(1<<k),repeat=d):
                if rank(basis)<d: continue
                spaces.add(tuple(sorted(lin(x,basis) for x in range(1<<d))))
            legal[d]={W for W in spaces if all(
                ((x>>top)&((1<<l)-1)) and (x>>(top+l)) for x in W if x)}
            assert Q(len(spaces)-len(legal[d]),len(spaces)) <= Q(2*(2**d-1)*(2**(k-l)-1),2**k-1)
        arrays=matrices(l)
        for A,B in product(arrays,repeat=2):
            defect=l-rank([x^y for x,y in zip(A,B)])
            hist=Counter()
            for R,S in product(left,repeat=2):
                core=tuple((p | lin(p,A)<<l)<<top for p in R)+tuple(
                    (p | lin(p,B)<<l)<<top for p in S)
                for C in product(range(1<<top),repeat=2*l):
                    rows=tuple(1<<i for i in range(top))+tuple(c|x for c,x in zip(C,core))
                    assert k-rank(rows)==defect
                    hist[left_kernel(rows)]+=1
                    calls+=1
            assert set(hist)==legal[defect] and len(set(hist.values()))==1
        print(f'row lift {l} to {k}, all inputs and all left kernels: {calls} draws',flush=True)
    for k in (2,3):
        mats=matrices(k)
        right=[P for P in mats if rank(P)==k]
        orbits={}
        for M in mats:
            orbits.setdefault(left_kernel(M),set()).add(M)
        for orbit in orbits.values():
            M=next(iter(orbit))
            hist=Counter(tuple(lin(x,R) for x in M) for R in right)
            assert set(hist)==orbit and len(set(hist.values()))==1
        print(f'right action in dimension {k}: {len(orbits)} left-kernel orbits',flush=True)

def thinned():
    # Dummy coins are independent across addresses. Positions in a mask are chunks.
    tested=0
    for masks in [(1,1,2,2,4,4,8,8),(3,6,12,9,2,5,8,10),(1,2,4,8,16,32,64,128),
                  (3,5,9,6,10,12,16,32),(3,12,48,192,1,16,128,5)]:
        n=len(masks)
        q=max(wt(m) for m in masks)
        t=Q(1,2**q)
        nc=1<<max(masks).bit_length()
        overall=Counter()
        for c in range(nc):
            for dummy in product(*(range(2**(q-wt(m))) for m in masks)):
                A=[m&c==m and not z for m,z in zip(masks,dummy)]
                B=[m&c==0 and not z for m,z in zip(masks,dummy)]
                overall[tuple(A),tuple(B)]+=1
        norm=sum(overall.values())
        def mean(f): return sum(f(a,b)*cnt for (a,b),cnt in overall.items())/norm
        assert mean(lambda a,b:Q(sum(a),n))==mean(lambda a,b:Q(sum(b),n))==t
        for i,j in product(range(n),repeat=2):
            assert mean(lambda a,b:Q(int(a[i] and b[j])))==t*t*(masks[i]&masks[j]==0)
        hit=mean(lambda a,b:Q(sum(a)*sum(b),n*n))
        if hit>=t*t/2:
            assert any(min(sum(a),sum(b))>=n*t/8 for a,b in overall)
        for k in (2,4,9):
            eta=Q(1,64)
            mass=0
            for (a,b),cnt in overall.items():
                x,y=Q(sum(a),n),Q(sum(b),n)
                D=(1+k*x)*(1+k*y)
                ra,rb=eta*x/(1+k*x),eta*y/(1+k*y)
                assert D*ra*rb==eta**2*x*y
                assert 1-(1-ra-rb)**(k-2)<=2*eta
                mass+=cnt*D/norm
            assert mass<= (1+k*t)**2
        tested+=norm
    # Scalar case of the row lift. Only 11 is singular, with relation (1,1).
    for a,b in product((0,1),repeat=2):
        rows=(1 if not a else 3, 2 if not b else 3)
        assert left_kernel(rows)==((0,3) if a and b else (0,))
    print('thinned ownership and weighted sampling:',tested,'coin outcomes',flush=True)

def flags():
    # Classes 0,1 are private candidates. 2 is mixed. Two payloads and 4 pad choices.
    count=0
    for colors in product(range(3),repeat=8):
        rows=[colors[:4],colors[4:]]
        pool=[min(Q(r.count(x),4) for r in rows) for x in range(2)]
        for row in rows:
            p=[Q(row.count(x),4) for x in range(2)]
            parts=[[Q(0)]*4 for _ in range(3)]
            for i,c in enumerate(row):
                if c<2: parts[c][i]=pool[c]/(4*p[c])
                parts[2][i]=Q(1,4)-parts[0][i]-parts[1][i]
            assert min(min(pr) for pr in parts)>=0
            assert list(map(sum,parts))==pool+[1-sum(pool)]
            for v in range(4): assert sum(pr[v] for pr in parts)==Q(1,4)
            count+=1
    print('ownership mixtures on two payloads with four pads, exact checks:',count,flush=True)

def compressed():
    """Test the alternative canonical-order implementation on actual streams."""
    def pack(seq):
        last=-1
        out=[]
        for x in seq:
            b=bin(x-last)[2:]
            out.append("0"*(len(b)-1)+b)
            last=x
        return "".join(out)

    def unpack(s):
        last=-1
        while s:
            n=s.index("1")
            last+=int(s[n:2*n+1],2)
            s=s[2*n+1:]
            yield last

    def invertible(B):
        P=1
        for i,x in enumerate(B):
            P=border(P,[z&((1<<i)-1) for z in B[:i]],x&((1<<i)-1),
                     sum(bit(z,i)<<j for j,z in enumerate(B[:i])),bit(x,i))
        return bit(P,len(B))

    count=0
    for n,d,tests in [(3,1,256),(4,1,60),(5,2,14),(6,2,6)]:
        K,table=ev(n,d)
        for q in range(tests):
            order=list(range(1<<n))
            rng.shuffle(order)
            colors=q if n==3 else rng.getrandbits(1<<n)
            state=[("",0),("",0)]
            seen=[[],[]]
            for x in order:
                c=bit(colors,x)
                rep,mask=state[c]
                seen[c].append(table[x])
                addrs=list(unpack(rep))
                for j in range(K):
                    if bit(mask,j): continue
                    piv=list(indices(mask))+[j]
                    B=[sum(bit(table[a],p)<<i for i,p in enumerate(piv)) for a in addrs+[x]]
                    if invertible(B):
                        state[c]=(pack(sorted(addrs+[x])),mask|(1<<j))
                        break
                assert wt(state[c][1])==len(list(unpack(state[c][0])))==rank(seen[c])
                count+=1
    print('compressed canonical basis, exact per-prefix comparisons:',count,flush=True)

def clipping():
    """Check rectangle normalization and entropy inequalities on small private-coin protocols."""
    import math
    # An illustrative protocol: Alice sends a private noisy bit, Bob sends a noisy answer.
    size=16
    def paired(x,y): return rank(((x^y)&3,(x^y)>>2))==2
    mu=[(x,y) for x in range(size) for y in range(size) if paired(x,y)]
    def kl(p,q):
        return 0 if p==0 else float(p)*math.log2(p/q)
    count=0
    for _ in range(24):
        a=[Q(rng.randrange(9),8) for i in range(size)]
        b=[[Q(rng.randrange(9),8) for i in range(size)] for j in (0,1)]
        den=Q(0)
        info=0.
        event=Q(0)
        alt=Q(0)
        s=2
        for i,j in product((0,1),repeat=2):
            f=[p if i else 1-p for p in a]
            g=[p if j else 1-p for p in b[i]]
            norm=sum(f)*sum(g)/size**2
            if not norm: continue
            mass=sum(f[x]*g[y] for x,y in mu)/len(mu)
            den+=mass
            F=[p*size/sum(f) for p in f]
            G=[p*size/sum(g) for p in g]
            for x,y in product(range(size),repeat=2):
                z=norm*F[x]*G[y]
                assert z==f[x]*g[y]
                bad=max(F[x],G[y])>2**s
                if bad: alt+=mass/size**2
                if paired(x,y):
                    info+=kl(z/len(mu),mass/size**2)
                    if bad: event+=z/len(mu)
        assert den==1 and alt<=Q(2,2**s)
        assert info+1e-9>=kl(event,alt)+kl(1-event,1-alt)
        count+=1
    print('toy private-coin protocols, normalization and binary KL bound:',count,flush=True)

def small_rank():
    # A representation of the two companion matrices, with the basis in column order.
    twins = [2, 3]
    triples = [4, 5, 2]
    tests=0
    for k in range(2,100):
        I=[1<<i for i in range(k)]
        for delta in range(1,k+1):
            if delta==1:
                P=[2,1]+I[2:]
                Q0=[3,2]+I[2:]
            else:
                P=triples.copy() if delta%2 else []
                while len(P)<delta:
                    P.extend([x<<len(P) for x in twins])
                Q0=[a^b for a,b in zip(I,P)]+I[delta:]
                P+=I[delta:]
            for u,v in product(range(2),repeat=2):
                Z=[(a^b if u else 0) ^ (c if v else a) for a,b,c in zip(I,Q0,P)]
                assert k-rank(Z)==delta*u*v
                tests+=1
    print('low-rank disjointness encodings and four input pairs:',tests,flush=True)


def split_coupling():
    # Every two-slot half law, including empty conditional fibers. -1 is an omitted point.
    count=0
    for colors in product((0,1),repeat=8):
        slots=[colors[:4],colors[4:]]
        gap=sum(abs(Q(slot.count(0),4)-Q(1,2)) for slot in slots)
        def conditional(slot):
            prob=Counter()
            for side in range(2):
                indices=[v for v,c in enumerate(slot) if c==side] or [-1]
                for v in indices: prob[v]+=Q(1,2*len(indices))
            assert sum(prob.values())==1
            return prob
        p,q=map(conditional,slots)
        dist=sum(abs(p[x]*q[y]-Q(int(min(x,y)>=0),16))
                 for x,y in product(range(-1,4),repeat=2))/2
        assert dist<=gap
        count+=1
    print('two-slot half coupling and empty conditional fibers:', count, flush=True)


def rectangular():
    # Fourier transform of the density of full-row-rank matrices.
    count=0
    for k in range(1,5):
        for r in range(1,k+1):
            size=1<<(r*k)
            ranks=[rank((v>>(k*i))&((1<<k)-1) for i in range(r)) for v in range(size)]
            spec=[int(x==r) for x in ranks]
            norm=sum(spec)
            assert 4*norm>size
            for j in range(r*k):
                mask=1<<j
                for i in range(size):
                    if i&mask: continue
                    x,y=spec[i],spec[i+mask]
                    spec[i],spec[i+mask]=x+y,x-y
            byrank={}
            for x,u in zip(spec,ranks):
                assert x==byrank.setdefault(u,x)
                assert x*x*2**(u*(r+k-u))<=64*norm*norm
                count+=1
    print('rectangular full-row-rank spectra, exact coefficients checked:',count,flush=True)


if __name__=='__main__':
    if not __debug__: raise RuntimeError("please run without -O")
    upper()
    central()
    fourier()
    rectangular()
    small_rank()
    split_coupling()
    lift()
    padded()
    flags()
    thinned()
    compressed()
    clipping()
    print('All finite checks passed. These tests do not prove the asymptotic theorems.')
