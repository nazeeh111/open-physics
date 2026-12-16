"""Prefix tests with overlapping noncommuting one-excitation projectors."""
from fractions import Fraction as Q
from itertools import product
from math import log

def mass(x,p):
    return p**sum(x)*(1-p)**(len(x)-sum(x))

def effect(y,i):
    n=len(y)
    if sum(y)!=1:
        return Q()
    return Q(9,25) if y[i] else (Q(16,25) if y[(i+1)%n] else Q())

def entropy(p):
    return 0 if p in (0,1) else -p*log(p)-(1-p)*log(1-p)

count=0
for n in (3,4,5):
    # The projectors onto (3|i>+4|i+1>)/5 have nonzero commutator.
    # Squared overlap is (12/25)^2, neither zero nor one.
    assert 0<Q(12,25)**2<1
    for pow2 in (3,5,8,14,20):
        p=Q(1,2**pow2)
        total=0
        for i in range(n):
            for z in product((0,1),repeat=i):
                q0,q1=[sum(mass(y,p)*effect((0,)*i+(a,)+y,i)
                         for y in product((0,1),repeat=n-i-1)) for a in (0,1)]
                assert abs(q1-Q(9,25))<=p*(n-i-1)
                assert q0<=p*(n-i-1)
                r=(1-p)*q0+p*q1
                mi=entropy(r)-(1-p)*entropy(q0)-p*entropy(q1)
                floor=p*(Q(9,25)*log(1/p)-log(2+n)-n-log(2))
                assert mi+1e-14>=floor
                total+=mass(z,p)*mi
                count+=1
        # Average output is diagonal Bernoulli product with entropy n H(p).
        assert total<=n*entropy(p)+1e-12

filters=0
for p in range(151):
    x=Q(p,11)
    f=4*x/(1+x)**2
    assert 0<=f<=min(1,4*x) and 1-f==(1-x)**2/(1+x)**2
    filters+=1
for R,d in product(range(1,33),range(10)):
    a=1024*(R+d+1)
    assert 2*R+d+Q(a,256)<Q(a-2*R,64)
print("conditional prefix checks",count)
print("squared detector defects, support margins",filters,320)
