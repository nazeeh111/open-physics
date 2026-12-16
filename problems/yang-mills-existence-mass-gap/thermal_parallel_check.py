"""Exact transfer, slab and tile normalization controls."""
from fractions import Fraction as F
from itertools import product
from math import prod

n=0
for lam in [F(1,7),F(1,2),F(2,3)]:
    v=[3,4]
    def k(g,x,y):
        return (1-lam**g)*F(v[x]*v[y],25)+int(x==y)*lam**g
    def z(g):
        return 1+lam**g
    for gaps in [(2,2,2),(2,3,5),(3,4,2)]:
        for lengths in [(0,1,2),(2,0,3),(1,1,1)]:
            circ=sum(gaps)+sum(lengths)
            norm=0
            for vals in product([0,1],repeat=6):
                a=vals[::2]; b=vals[1::2]
                raw=prod(k(lengths[j],a[j],b[j])*
                    k(gaps[j],b[j],a[(j+1)%3]) for j in range(3))
                norm+=raw
                rhs=prod(k(lengths[j],a[j],b[j])**2*
                    k(gaps[j-1],a[j],a[j])*k(gaps[j],b[j],b[j])
                    for j in range(3))
                assert (raw/z(circ))**2 <= rhs
                n+=1
            assert norm==z(circ)
            assert prod(z(g) for g in gaps)<=z(2)**3
            # Top normalization matters. The same weights at half norm
            # keep their periodic law but an alleged z(2)^3 would be <1.
            assert (z(2)/4)**3 < 1
for t in [2,6,14,80]:
    for j in range(2,42):
        s=32*t
        # First and last cells have the same seam gap, indexed by
        # initial vertices. Endpoints + fixed halos can consume t.
        for at in [12,28]:
            assert at-1-(at-6)==5 and (at+6)-(at+1)==5
        L=s*j
        assert F(6*j*L**3,j**4)==6*s**3
        assert F(L**4,j**4)==s**4
print(n,'normalized slabs, 27 failed raw scales, 160 tile counts')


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
