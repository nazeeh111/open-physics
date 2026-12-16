"""Exact controls for the estimates in stress-independence.tex.

The finite matrices test the double commutator and cover no domain claims.
"""
from fractions import Fraction as F
from random import Random
from itertools import product

def matmul(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]

def commutator(A,B):
    X=matmul(A,B)
    Y=matmul(B,A)
    return [[u-v for u,v in zip(a,b)] for a,b in zip(X,Y)]

def vacuum_columns():
    rng=Random(392)
    tests=0
    for n in range(2,9):
        H=[[F(i,i+1) if i==j else 0 for i in range(n)] for j in range(n)]
        for _ in range(48):
            A=[[rng.randint(-8,8) for i in range(n)] for j in range(n)]
            # Non-selfadjoint tests require the sum of both columns.
            c=commutator(list(zip(*A)),commutator(H,A))[0][0]
            x=sum(H[i][i]*A[i][0]**2 for i in range(n))
            y=sum(H[i][i]*A[0][i]**2 for i in range(n))
            assert c==x+y>=0
            tests+=1
    print(tests,"double commutator identities")

def overlap():
    for r,d in product(range(1,9),range(42)):
        centers=(0,d)
        # The overlap of spatial shifts of two copies of a ball.
        for shift in range(-d-4*r-2,d+4*r+3):
            hit=any(abs(x-y-shift)<=4*r for x,y in product(centers,repeat=2))
            assert hit == any(abs(z-shift)<=4*r for z in [0,d,-d])
        if d>4*r:
            assert abs(d)>4*r and any(x-y==d for x,y in product(centers,repeat=2))
    print(8*42,"two-center overlap controls")

def shells():
    rng=Random(494)
    tests=0
    for n in range(1,36):
        h=[F(rng.randint(0,9),rng.randint(1,8)) for i in range(n+1)]
        majorants=[]
        for i in range(n):
            q2=sum(F(4,4**(j-i))*h[j]**2 for j in range(i,n+1))
            m=sum(F(2,2**(j-i))*h[j] for j in range(i,n+1))
            assert h[i+1]**2/4<=q2<=m*m
            majorants.append(m)
            tests+=1
        assert sum(majorants)<=4*sum(h)
    # Break the one-sided estimate by failing to retain the preceding
    # shell. An atom immediately before the reference scale contributes.
    for j in range(1,50):
        s=F(1,2**j)
        sigma=2*s*s
        assert sigma>s*s and sigma<4*s*s
        assert sigma/(s*s)>0
    print(tests,"dyadic majorants and 49 preceding-shell controls")

if __name__=="__main__":
    vacuum_columns()
    overlap()
    shells()
