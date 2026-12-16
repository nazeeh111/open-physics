"""Exact finite arithmetic for the maximal order proof."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm

def rho(n,p,x):
    if n==0 or x%p**n==0:
        return F(1)
    return F(-1,p-1) if x%p**(n-1)==0 else F(0)


corners=0
for a,b in product((F(-1,2),F(0),F(1)),repeat=2):
    assert abs(a)*(1-b/2)+abs(b)*(1-a/2)<=F(3,2)
    corners+=1

gains=0
for p in (3,5,7,11,13,17):
    for l in range(1,4):
        for x in range(p**l):
            z=rho(l,p,x)
            c=F(2,p)+(1-F(2,p))*z
            assert abs(z)<=c<=1
            gains+=1

mask=0
for a,b,y,z in product((F(-1),F(-1,2),F(0),F(1)),(F(-1,4),F(0),F(1)),
                       (F(-1),F(-1,2),F(0),F(1)),(F(-1),F(-1,2),F(0),F(1))):
    assert b*(a*(y+z)-y*z)<=1
    mask+=1

cases=special=0
for a,b in product(range(1,101),repeat=2):
    if a==b or not b<2*a<4*b or gcd(a,b)!=1:
        continue
    n=max(a,b)
    assert n>=3
    both=any(v%2==0 for v in (a,b)) and any(v%3==0 for v in (a,b))
    if both:
        assert F(2*n,3)>=2
    elif (a*b)%3==0:
        assert n>=5 and F(2*n,6)>F(4,3)
    elif (a*b)%2==0:
        assert n>=5
        if n==5:
            assert min(a,b)==4
            special+=1
        else:
            assert F(2*n,9)>=F(4,3)
    cases+=1

ram=0
for p1,p2 in ((2,3),(3,5),(2,7),(5,7)):
    powers=range(0,3)
    for a,b,c,d in product(powers,repeat=4):
        i,j=max(a,b),max(c,d)
        ni=i-int(a==b and a>0 and p1 in (2,3))
        nj=j-int(c==d and c>0 and p2 in (2,3))
        for x,y in product(range(p1**i),range(p2**j)):
            rr=rho(a,p1,x)*rho(c,p2,y)
            tt=rho(b,p1,x)*rho(d,p2,y)
            assert rr+tt-rho(ni,p1,x)*rho(nj,p2,y)<=1
            ram+=1
assert special==2
print(corners,"rotation bounds,",gains,"gain factors,",mask,
      "union corners,",cases,"coprime pairs,",special,
      "4/5 endpoint cases,",ram,"Ramanujan mask inequalities")
