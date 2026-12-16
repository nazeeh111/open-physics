"""Exact transfer spectrum and lower-limit bookkeeping."""
from fractions import Fraction as F
from itertools import product

def z(v,p):
    return sum(x**p for x in v)
n=0
for v in [(1,),(1,1),(2,1),(13,7,5,3)]:
    for step,k in product([1,3,9],[1,2,3,4]):
        g,P=4*step,4*k*step
        w=[F(t,max(v)) for t in v]
        # Exponentiate after clearing the denominator of g/P.
        assert F(z(v,g)**k,z(v,P))==z(w,g)**k/z(w,P)>=1
        if len(v)>1:
            assert z(w,P)>1
        n+=1
for a,b,c,d in product(range(3), repeat=4):
    # Periodic regulator arrays, two limit points on each index.
    # Taking inner then outer lower limits computes the minimum.
    slab=min(a+c,a+d,b+c,b+d)
    assert slab==min(a,b)+min(c,d)
    # The entropy term may oscillate in antiphase with the pressure.
    cost=max(a,b,c,d)
    shifts=[a,b,c,d]
    charges=[a+c,a+d,b+c,b+d]
    lhs=min(x+y for x,y in zip(charges,shifts))
    assert lhs<=slab+cost
print(n,'spectral ratios and 81 paired lower-limit controls')
