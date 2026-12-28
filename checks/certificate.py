"""Produce or independently check the 126 groups for n=11. Masks are decimal."""
import csv
import sys
from pathlib import Path
from math import comb

path=Path(__file__).with_name('central-11.csv')
d=5
n=2*d+1

if '--generate' in sys.argv:
    from strengthened import chain
    pairs=chain(n,d)
    with path.open('w',newline='',encoding='ascii') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('i','P','Q','V','W'))
        for j in range(len(pairs)//2):
            p,v=pairs[2*j]
            q,w=pairs[2*j+1]
            out.writerow([j+1,p,q,v,w])

def require(b):
    if not b: raise ValueError('certificate check failed')

with path.open(newline='',encoding='ascii') as f:
    rdr=csv.reader(f)
    require(next(rdr)==['i','P','Q','V','W'])
    data=[tuple(map(int,row)) for row in rdr]
require(2*len(data)==comb(2*d,d))
points=set()
high=[]
for j,(i,p,q,v,w) in enumerate(data,1):
    require(j==i)
    for x in (p,q,v,w):
        require(0<=x<1<<n and x not in points)
        points.add(x)
    require(p.bit_count()==q.bit_count()==d)
    require(v.bit_count()==w.bit_count()==d+1)
    # Diagonal [[1,0],[1,1]], rows V,W and columns P,Q.
    require((v&p)==p and (v&q)!=q and (w&p)==p and (w&q)==q)
    # All blocks above the diagonal are zero.
    for y in high: require(y&p!=p and y&q!=q)
    high.extend((v,w))
print(f'Certificate verified: {len(data)} blocks on {len(points)} distinct points.')
