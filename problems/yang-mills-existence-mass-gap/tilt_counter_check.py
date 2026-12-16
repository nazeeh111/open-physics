"""Finite placement and thermal-response controls for the slab example."""
from math import log,exp
from fractions import Fraction as Q


def active(n,start,j):
    return (j-start)%n<n//2


checks=0
for n in range(4,85,4):
    for j in range(n):
        k=(j+n//2)%n
        a=(j+n//4)%n
        assert (2*a-j)%n==k
        occupations=[int(active(n,r,j)) for r in range(n)]
        opposite=[int(active(n,r,k)) for r in range(n)]
        assert Q(sum(occupations),n)==Q(1,2)
        assert Q(sum(opposite),n)==Q(1,2)
        assert not any(x*y for x,y in zip(occupations,opposite))
        checks+=1
    for width in range(1,n//2+1):
        m=sum(all(active(n,r,j) for j in range(width)) for r in range(n))
        assert m==n//2-width+1
print(checks,"placement pairs violating reflection positivity, all subcritical block lengths")

count=0
for t in range(1,37):
    for j in range(1,13):
        z=t*j/28
        p=1/(1+exp(z))
        excess=-p*log(p)-(1-p)*log(1-p)-z*p
        target=log(1+exp(-z))
        assert abs(excess-target)<1e-13
        assert excess>target/2
        count+=1
print(count,"binary optimal scores above the entropy-density prediction without reflections")
