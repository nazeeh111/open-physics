"""Exact null-character, negative Liouville, and incomplete-heat controls."""
from fractions import Fraction as F
from math import comb

alpha,beta=F(1,4),F(3,4)
def polynomial(u,m):
    return (u-alpha)*(beta-u)*(4*u*(1-u))**(2*m)

def integral(m):
    # Lebesgue in character chi, u=(1+6 chi)/8 in [1/8,7/8].
    ans=F()
    for j in range(2*m+1):
        pref=4**(2*m)*comb(2*m,j)*(-1)**j
        for k,z in enumerate((-alpha*beta,alpha+beta,-1)):
            n=2*m+j+k+1
            ans+=pref*z*(F(7,8)**n-F(1,8)**n)*F(4,3*n)
    return ans
controls=0
for m in range(1,7):
    mean=integral(m)
    assert 0<mean<=F(1,16)*F(2,3)
    for j in range(257):
        u=F(j,64)
        assert polynomial(u,m)<=int(alpha<u<beta)*F(1,16)
        controls+=1
    for n in range(32,36):
        # Outlier on negative energies of L, with tiny positive mass.
        mass=F(1,2**(n*n))
        value=(1-mass)*mean+mass*polynomial(F(2**n),m)
        assert value>mean/2 and value<mean
    # A positive square alone gives false evidence from outside the band.
    assert (4*2*(1-2))**(2*m)>1 and polynomial(2,m)<0
# Same first heat moment as an interior point, but entirely outside.
assert (F(1,8)+F(7,8))/2==F(1,2)
# One-site transfer with hidden lower level. Tensor powers cancel volume.
nthermal=0
for P in (4,8,12):
    for v in range(2,14,2):
        u=F(2,3)**v
        main=(1+u**2)**(P**3)
        hidden=(1+u)**(P**3)
        assert main<hidden<main*hidden
        nthermal+=1
print("minorant controls and thermal product tests",controls,nthermal)
print("atomless weight at degree 6",integral(1))
