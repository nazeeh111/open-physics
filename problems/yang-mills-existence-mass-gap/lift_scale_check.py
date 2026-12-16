"""Exact arithmetic for the transport-in-scale cylinder."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from random import Random

R = Random(42988)
counts=Counter()

def cell_centers(H,J,x,axis):
    layers=[]
    for j in range(3,J+1):
        n=1<<j
        r=Q(H,n)
        y=tuple(q+(k==axis) for k,q in enumerate(x))
        intervals=[]
        for a,b in zip(x,y):
            lo=Q(a)/r
            hi=Q(b)/r
            intervals.append(range(-((-lo)//1)-1,hi//1+1))
        C=[]
        for z in product(*intervals):
            p=tuple((i+Q(1,2))*r for i in z)
            C.append((r,tuple(v%H for v in p)))
        assert 1<=len(C)<=24
        layers+=C
    return layers

def dist(H,p,q):
    return max(min(abs(a-b),H-abs(a-b)) for a,b in zip(p,q))

def powersum(h):
    # Union of all bad cells containing a site weighted by reciprocal base area.
    t=Q(0)
    for j in range(11):
        r=Q(h,1<<j)
        if r>=1:
            t+=r**-4
    return t

for H in (16,31,64,91,257,768,1024,4097,65537,1048583):
    J=H.bit_length()-1
    probes=[(0,0,0,0), (H-1,H-1,H-1,H-1), (H//2,)*4,
            tuple(min(H-1,H*i//4) for i in range(4))]
    probes += [tuple(R.randrange(H) for _ in range(4)) for _ in range(4)]
    for idx,x in enumerate(probes):
        L=cell_centers(H,J,x,idx%4)
        for i,(r,p) in enumerate(L):
            for s,q in L[:i]:
                assert 2*dist(H,p,q)>=min(r,s)
                counts['distinct_centers']+=1
        for l in range(1,J-1):
            rmin=Q(H,1<<(l+2))
            near=sorted(dist(H,x,q) for r,q in L if r>=rmin)
            if len(near)>=2:
                assert near[1]>=rmin/4
                assert rmin*sum(1/d for d in near[1:])<300
            for j in range(l+2):
                radius=rmin*2**j/4
                assert sum(1 for r,p in L if r>4*radius and dist(H,p,x)<=radius)<=1
                counts['large_center']+=1
            counts['sum_except_nearest']+=1
        for n in (1,2,4,8,16,H):
            L0=Q(n,H)
            radii=[Q(H,2**j) for j in range(3,J+1)]
            assert sum(r**-4 for r in radii if r*L0>=1) <= Q(16,15)*L0**4
            assert sum(r*min(L0,1/r)**2 for r in radii) <= 4*L0
            assert sum(1/r for r in radii if r>=1/L0) <= 2*L0
            counts['dyadic_integrals']+=1

# Deliberately move every scale origin so that its selected cell has the
# same horizontal center. The sum-minus-largest need not stay bounded.
for m in (8,16,32,64):
    rmin=16
    radii=[rmin*2**j for j in range(m)]
    distorted=[Q(4) for _ in radii]
    assert rmin*sum(1/q for q in distorted[1:]) == 4*(m-1)
    counts['coincident_countertests']+=1

# Dependence on a uniform event per threshold cannot produce one choice
# by choosing independently optimal gauges. Probe the log-vs-weak distinction.
for m in (3,5,10,15,20):
    histogram=[(Q(1,2**j),2**(4*j)) for j in range(m)]
    weak=max(t**4*sum(c for y,c in histogram if y>=t) for t,_ in histogram)
    assert weak<=Q(16,15) and sum(t**4*c for t,c in histogram)==m
    counts['endpoint_histograms']+=1
print(dict(counts))
