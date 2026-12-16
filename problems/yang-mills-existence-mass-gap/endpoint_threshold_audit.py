"""Independent packet controls for an endpoint pressure lower bound."""
from fractions import Fraction as F
from itertools import product

tests=0
for D,j,q in product((1,2,4,7,16),range(3),range(8,13)):
    ratio=F(D*2**j,2**q)
    assert ratio<1
    for R in (4,16,64,256):
        N=R.bit_length()-1
        # Exact majorant after division by R^{-j} W(1/R).
        shell=sum(F(2**((l+1)*j)*D**(l+1), 2**(q*l)) for l in range(N))
        assert shell< D*2**j/(1-ratio)
        tests+=1

# Mere visibility need not imply a polynomial lower mass.
for n in range(2,20):
    # W(2^{-n})=2^{-2^n} violates any uniform doubling and, eventually,
    # W(1/R)>=R^{-7} for R=2^n.
    assert (2**n-2**(n-1))==2**(n-1)
    if n>5: assert 2**n>7*n

checks=0
for m,r,den in product((1,2,5,7),range(1,40),range(1,10)):
    # Kinematic identity on a rational squared momentum radius <=O(r^-2).
    E=F(m)+F(1,r*r*den)
    squared=E**2-m**2
    assert E-m==squared/(E+m)
    for j in (1,2):
        assert (E-m)**j<=(squared/(2*m))**j
        assert (E-m)**j*r**(2*j)==F(1,den**j)
        checks+=1

# Spatial samples at integer sites cannot distinguish two momenta
# differing by 2*pi in a coordinate. Check phases modulo one exactly.
aliases=0
for z,j in product(range(-17,18),range(1,8)):
    p=F(j,31)
    assert (z*p)%1==(z*(p+1))%1
    aliases+=1
print(tests,checks,aliases)
