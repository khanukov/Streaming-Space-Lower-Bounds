"""Small independent controls for the placement estimates. No asymptotic inference."""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb

def run():
    # The first nontrivial balanced construction, n=3,d=1.
    points=range(8)
    quads=[(x,y,z,w) for x,y,z,w in permutations(points,4) if x^y^z^w]
    assert len(quads)==8*7*6*4
    bounds=[]
    for s in map(set,combinations(points,4)):
        k=sum(x in s and y in s and z not in s and w not in s for x,y,z,w in quads)
        bounds.append(Fraction(k,len(quads)))
    assert min(bounds)==Fraction(1,14)
    print('n=3: 70 midpoint cuts, 1344 ordered affine frames, minimum success',min(bounds))
    for n in range(3,160):
        for d in range(1,(n+1)//2):
            central=n==2*d+1
            m=comb(n-3,d-1) if central else comb(n-1,d)
            ratio=(Fraction(d*(d+1),2*(2*d+1)*(2*d-1)) if central
                   else Fraction(n-d,n))
            assert ratio==Fraction(m,comb(n,d)) and 8*m>comb(n,d)
    for n in range(3,32):
        N=1<<n
        for p in range(1,21):
            for gamma in (Fraction(1,3),Fraction(1,2),Fraction(1,100),Fraction(1,1)):
                b=1+(gamma*(N-1))//(16*p)
                chunks=(p*N+b-1)//b
                assert Fraction(4*p*(b-1),N-1) <= gamma/4
                assert chunks <= 1+32*p*p/gamma
                L=-(-8//gamma)
                assert Fraction((N+L-1)//L-1,N-1) <= Fraction(1,L)
    print('dimension ratios through n=159 and finite chunk inequalities passed')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('do not disable assertions')
    run()
