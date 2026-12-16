"""Rational interpolation and finite KMS-pair controls."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import log

def gap(lst,p):
    return min(min((x-y)%p,(y-x)%p)
               for i,x in enumerate(lst) for y in lst[i+1:])

n=0
for P in (8,10,12,24):
    # d=1. Even on real row/column neighborhoods of width d/8 all
    # projected gaps clear d/2. The other coordinate is fixed.
    for h,k,v in product((-Q(1,8),-Q(1,16),Q(0),Q(1,16),Q(1,8)),
                         (-Q(1,8),Q(0),Q(1,8)),
                         (-Q(1,32),Q(1,32))):
        for sign in (-1,1):
            proj=[1+h+k+sign*(h-k),0,
                  1+sign*(Q(P,2)+v),sign*Q(P,2)]
            assert gap(proj,P)>=Q(1,2)
            n+=1
r=Q(6,5)
assert r*r<Q(3,2)
assert (r-1/r)/2>Q(1,8)
R=Q(3,2)
assert (R+1/R)/2<2

def matmul(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def sub(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def adj(a):
    return [[z.conjugate() for z in col] for col in zip(*a)]
def comm(a,b):
    return sub(matmul(a,b),matmul(b,a))
rng=Random(190399)
kms=0
for dim in range(2,7):
    def mat():
        return [[complex(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(dim)]
                for _ in range(dim)]
    for _ in range(12):
        a,b=mat(),mat()
        v=[complex(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(dim)]
        # Smeared matrix entries. The test in the conjugate commutator
        # is exactly conjugate transpose after reversing indices.
        smeared=[[a[i][j]*(v[i]-v[j].conjugate()+1j) for j in range(dim)]
                 for i in range(dim)]
        c=comm(smeared,b)
        d=comm(adj(smeared),adj(b))
        weight=[2**(-k) for k in range(dim)]
        trace=sum(weight[i]*d[i][j]*weight[j]*c[j][i]
                  for i,j in product(range(dim),repeat=2))
        norm=sum(weight[i]*(c[i][j]*c[i][j].conjugate()).real*weight[j]
                 for i,j in product(range(dim),repeat=2))
        assert trace==-norm and norm>0
        kms+=1
# Near, far and tail exponent requirements for all tested exponents.
for i in range(1,50):
    d=Q(i,100)
    q=(1+1/(2*d))/2
    a=1/d-1-q
    assert q>1 and a>q-1 and (1/d-1)/q>1
print("tilted grid and contour controls",n,"KMS sign controls",kms)
print("strict sub-square-root exponent controls",49)
