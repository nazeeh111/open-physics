"""Finite dyadic path and covariance controls, with nondivisible periods."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import sqrt,cos,sin

counts=Counter()
for q in (2,4,8,16):
    for H in (5*q,5*q+1,6*q-1):
        for x in range(H):
            used={}
            for alpha in range(q):
                candidates=set()
                for endpoint in (x,x+1):
                    weights={endpoint:Q(1)}
                    r=1
                    while r<q:
                        mass=Counter()
                        for p,w in weights.items():
                            if (p-alpha)%(2*r)==0:
                                mass[p]+=w
                            else:
                                mass[p-r]+=w/2
                                mass[p+r]+=w/2
                        assert sum(mass.values())==1
                        assert len(mass)<=2
                        assert all(abs(y-endpoint)<2*r and (y-alpha)%(2*r)==0 for y in mass)
                        weights=mass
                        r*=2
                    candidates.update(y%H for y in weights)
                for y in candidates:
                    assert used.setdefault(y,alpha)==alpha
                counts['disjoint_seed_sets']+=1
        r=1
        while r<q:
            for axis in ('along','across'):
                mass=Counter()
                for x,alpha in product(range(H),range(q)):
                    if (x-alpha)%r: continue
                    step=0 if (x-alpha)%(2*r)==0 else r
                    offsets=[-step] if axis=='along' or not step else [-r,r]
                    for d in offsets:
                        p=x+d
                        y=p%H
                        a=(alpha+y-p)%q
                        assert (y-a)%(2*r)==0
                        if (y-alpha)%(2*r):
                            counts['wrong_offset']+=1
                        mass[y,a]+=Q(1,len(offsets))
                assert len(mass)==H*q//(2*r)
                assert all(w==2 for w in mass.values())
                counts['parent_mass']+=len(mass)
            r*=2
# Whitening of 2x2 columns. These independent columns arise from sums of
# distinct seeds with matrix-valued coefficients.
def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):
    return list(map(list,zip(*A)))
def plus(A,B):
    return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def times(A,s):
    return [[x*s for x in a] for a in A]
def dist(A,B):
    return sqrt(sum((x-y)**2 for a,b in zip(A,B) for x,y in zip(a,b)))
def rot(t):
    return [[cos(t),-sin(t)],[sin(t),cos(t)]]
I=rot(0)
def whitener(A):
    C=mul(A,tr(A))
    a,b=C[0]
    _,d=C[1]
    h=sqrt(a*d-b*b)
    return times([[d+h,-b],[-b,a+h]],1/(h*sqrt(a+d+2*h)))
for j in range(1,81):
    p=j/81
    A=[[p,.2*p,.1,1-p],[.1*p,.8,p,.3]]
    B=[[p,.2*p+.01,.1,1-p],[.1*p,.8,p+.01,.3]]
    W=mul(whitener(A),A)
    assert dist(mul(W,tr(W)),I)<1e-12
    U=rot(j*.14)
    assert dist(mul(U,W),mul(whitener(mul(U,A)),mul(U,A)))<1e-12
    assert dist(W,mul(whitener(B),B))<=40*dist(A,B)
    counts['whitened']+=1
assert counts['wrong_offset']>0
print(dict(counts))
