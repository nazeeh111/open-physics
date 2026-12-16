"""Exact central-support and positive-energy continuation controls."""
from fractions import Fraction as Q
from itertools import product, permutations

def merge(p,block):
    return tuple(sum(p[i] for i in b) for b in block)
def distance(p,q):
    return sum(abs(x-y) for x,y in zip(p,q))
def support(x):
    return tuple(i for i,w in enumerate(x) if w)
seen=0
for a,b,c in permutations(range(3)):
    for m,n in product(range(1,11),repeat=2):
        p=[Q(0)]*3
        q=p.copy()
        p[a]=Q(m,11); p[b]=1-p[a]
        q[c]=Q(n,11); q[b]=1-q[c]
        assert distance(p,q)==2-2*min(p[b],q[b])<2
        assert support(p)!=support(q)
        # Restrictions to coordinates a and c identified have
        # the same faithful central support.
        block=((a,c),(b,))
        assert support(merge(p,block))==support(merge(q,block))==(0,1)
        # Disjoint supports have exactly distance two.
        assert distance(p,tuple(int(i==c) for i in range(3)))==2
        seen+=1

def unit(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)
def cmul(u,v):
    return u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0]
# The orbit of a nonzero projection of the vacuum cannot stay
# inside a proper hyperplane on an open interval. Check the finite
# nonnegative integer energy analogue by the Vandermonde determinant.
count=0
for k in range(1,10):
    for scale in (1,10,100,1000):
        z=[unit(Q(i+1,k*scale)) for i in range(k)]
        det=(Q(1),Q(0))
        for i in range(k):
            for j in range(i):
                det=cmul(det,(z[i][0]-z[j][0],z[i][1]-z[j][1]))
        assert det!=(0,0)
        count+=1
print("strict overlap without equal support",seen)
print("positive energy orbit Vandermonde examples",count)
