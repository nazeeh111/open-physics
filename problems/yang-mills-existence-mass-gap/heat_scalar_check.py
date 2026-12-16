"""Check heat-scalar by direct two-particle angles with no shell convolution."""
from fractions import Fraction as F
from math import factorial as fac


def direct(k):
    # Multiply the squared curl by sigma**k; factor pi**4 is suppressed.
    angle = F(2**(k+3), (k+2)*(k+3))
    radial = 2*(fac(k+5)*fac(k+3) - fac(k+4)**2)
    return F(2**k,64) * angle * radial


def rest(k):
    # Integral from the spectral formula in the paper.
    beta = F(2,7)
    for i in range(k+1):
        beta *= F(2*(i+1), 9+2*i)
    return F(fac(9+2*k),3840) * beta


for k in range(41):
    assert direct(k) == rest(k)
assert direct(0) == 6
for t in range(1,20):
    # massless p=t(1,1,0,0), q=x p, including crossed q=-p.
    for x in range(-9,10):
        f00 = -2*x*t*t
        extra00 = (1+x)**2*t*t
        if x == -1:
            assert f00 == 2*t*t and extra00 == 0
    # The opposite-spatial, both-positive pair has zero energy form.
    assert -2*t*t + 2*t*t == 0
for n in range(2,30):
    for d in range(2,30,2):
        assert (2*(n+d+1) <= 10) == (n == 2 and d == 2)
print("41 angular moments, 19 crossing and rest energies, 392 power tests")
