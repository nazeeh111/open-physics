"""Finite exact checks of algebra used in the notes, not of analytic claims."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

def P(k):
    return k*(k-1)

for k,d in product(range(-8,9), range(1,10)):
    assert P(k-d)+P(k+d)-2*P(k)==2*d*d
for n in range(50):
    for s in range(n+1,8*n+13):
        d=s-n
        val=P(-s)*P(s-2*n)-P(-n)**2
        assert val==d*d*(d*d-2*n*n-2*n-1)
        if s>=5*n+3: assert val>0

# All smaller third-pole indices for dominant orders at most 400.
for j in range(2,401):
    for k in range(1,j):
        r=2*(j-k)
        for d in (0,1):
            s=d+2*j
            assert -2-d-2*k+min(s-1,d+3*k)>=-1
            assert r+min(s-1,d+3*k)>=s+1

# Inverse-cube force-form derivatives at three distinct slopes.
for slopes in combinations(range(-6,7),3):
    h=[F(1,prod(u-v for v in slopes if v!=u)) for u in slopes]
    moments=[sum(x*u**d for x,u in zip(h,slopes)) for d in range(4)]
    assert moments[:3]==[0,0,1]
    dh=[x*(u-moments[3]) for x,u in zip(h,slopes)]
    assert [sum(x*u**d for x,u in zip(dh,slopes)) for d in range(3)]==[0,1,0]
    assert sum(y*y/x for x,y in zip(h,dh))==1

# A skew connection in a null frame, conjugated by exp(xi*N).
def mat(f): return [[f(i,j) for j in range(3)] for i in range(3)]
def mul(a,b): return mat(lambda i,j:sum(a[i][k]*b[k][j] for k in range(3)))
def shear(x): return [[1,0,0],[x,1,0],[-x*x/2,-x,1]]
for a,b,c in product(range(-4,5),repeat=3):
    if not b: continue
    B=[[a,b,0],[c,0,-b],[0,-c,-a]]
    v=F(-a,b)
    C=mul(shear(-v),mul(B,shear(v)))
    assert C==[[0,b,0],[C[1][0],0,-b],[0,-C[1][0],0]]

# All support pairs with at least two but fewer than six active edges.
# A candidate unequal-label support is removed if a common label block
# must be zero at an endpoint of each possible unequal edge, or if only
# one nonzero label block remains (positive centered labels).
edges=set(combinations(range(4),2))
def subsets(s):
    for size in range(1,len(s)+1):
        yield from map(set,combinations(sorted(s),size))
def plausible(g,s):
    components=[{i} for i in range(4)]
    for i,j in g-s:
        a,b=components[i],components[j]
        for v in a|b: components[v]=a|b
    if any(components[i]==components[j] for i,j in s): return False
    zero=set().union(*(components[i] for i in range(4) if all(i not in e for e in s)))
    if any(i in zero and j in zero for i,j in s): return False
    return len({tuple(sorted(components[i])) for i in range(4) if i not in zero})>=2
def matching(s): return len(s)==2 and len(set().union(*s))==4
hits=0
for g in subsets(edges):
    if len(g) not in range(2,6): continue
    for a in subsets(g):
        for b in subsets(g-a):
            if plausible(g,a) and plausible(g,b):
                hits+=1
                assert matching(g) or matching(a) and matching(b) and g==a|b
assert hits==12
print('Exact sampled identities passed; all 12 surviving labeled support patterns are matchings or opposite edges of a four-cycle.')
