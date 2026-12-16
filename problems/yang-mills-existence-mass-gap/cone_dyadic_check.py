"""Exact rational controls for dual reflection via Stieltjes fractions."""
from fractions import Fraction as F
from itertools import product
from math import prod

tests=0
for weights in product([0,1,3],repeat=4):
    a=[4**i for i,v in enumerate(weights) if v]
    w=[weights[i] for i,v in enumerate(weights) if v]
    if not a:
        continue
    for c in (F(1,3), F(2), F(8,7)):
        # Numerator of g+c after clearing its distinct active denominators.
        def P(z):
            return c*prod(z+b for b in a)+sum(
                u*t*z*prod(z+b for b in a if b!=t) for u,t in zip(w,a))
        assert P(0)>0
        for i,b in enumerate(a):
            assert (-1)**(i+1)*P(-b)>0
        tests+=1
# A negative coefficient invalidates the increasing interlacing proof.
assert F(1,2)*(1+1)-1==0  # A new positive pole at z=1.

for j in range(1,100):
    # Doubling by 3/2 corresponds to an allowed exponent strictly below 1.
    L=[2**(i*i//j) for i in range(20)]
    M=[min(F(3,2)**(i-k)*L[k] for k in range(i+1)) for i in range(len(L))]
    assert all(x<=y for x,y in zip(M,L))
    assert all(x<=y<=F(3,2)*x for x,y in zip(M,M[1:]))
    assert sum(1/x for x in M)<=3*sum(F(1,x) for x in L)
print(tests,'interlacing tests, 99 growth minorants')
