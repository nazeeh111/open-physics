"""Exact checks of reflected roots and conditional entropy identities."""
from fractions import Fraction as F
from math import prod
from itertools import product

nroot=nreject=0
# Each block uses unit Perron vector (3/5,4/5) and marked kernel c e12.
# The unmarked rank-one kernel dominates each tested nonnegative mark.
for c,p in product((F(1,8),F(1,5),F(1,3),F(2,5)),(F(1,3),F(1,7),F(1,81))):
    assert c<=F(12,25)
    first=F(12,25)*c
    def b(n): return F(16,25)*c**(2*n) if n else F(1)
    def a(n): return p*b(n)+(1-p)*F(1,16)**(2*n)
    for n in range(1,13):
        assert b(n)**2<=b(n-1)*b(n+1)
        assert a(n)**2<=a(n-1)*a(n+1)
        assert first**(2*n)<=b(n)
        assert p*first**(2*n)<=a(n)
        nroot+=1
    # Omitting the adjoint gives B^2=0, contradicting the first root.
    nreject+=first**2>0

def power(counts):
    return prod(x**x for x in counts if x)
entropy=0
for a,b,c,d in product(range(1,5),repeat=4):
    joint=(a,b,c,d)
    first=(a+b,c+d)
    second=(a+c,b+d)
    N=sum(first)
    ref=(F(1,3),F(2,3))
    # All ratios are exponentials of N times the entropy quantity.
    I=F(N**N*power(joint),power(first)*power(second))
    meanKL=F(power(joint),power(first))/(ref[0]**second[0]*ref[1]**second[1])
    KL=F(power(second),N**N)/(ref[0]**second[0]*ref[1]**second[1])
    assert I>=1 and meanKL==I*KL
    entropy+=1
print(nroot,nreject,entropy)
