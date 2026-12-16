"""Controls for the real majorant, cusp loss and cutoff-independent covers."""
from fractions import Fraction as Q
from math import atan, factorial, floor, lcm, pi, sqrt
from itertools import product


def exact_cusp():
    count = rejected = 0
    for n,k in product(range(-256,257),range(1,34)):
        y = Q(n,256)
        q = Q(k,33)
        loss = 2*(1+y)/(2+y)*(1-q*abs(y)/(2+y))
        residual = 1+y/2 - q*abs(y)/2 - loss
        assert residual == y*y*(2+y-q*abs(y))/(2*(2+y)**2)
        assert residual >= 0
        rejected += int(residual < q*abs(y)/2)
        count += 1
    return count, rejected


def slope_checks():
    # Parameterize the ray by Pythagorean data, avoiding cancellation.
    a = 2/pi
    count = 0
    for i in range(401):
        r = 2**(i/40)
        w = sqrt(r*r-a*a)
        H = a*a/(r+w)+a*atan(w/a)
        assert H <= 1-2/(pi*pi*r) + 3e-15
        assert r*(1-H) >= 2/pi**2 - 1e-12
        assert r*(1-H) <= 2/pi**2 + 0.02/r**2
        count += 1
    return count


def cover_grids():
    total = misaligned = 0
    for den in range(2,14):
        # Independent non-nested meshes; floor argument verified exactly.
        for M in (4,28,92,300):
            for n in (factorial(den)**2 + 1,factorial(den+1)**2 - 1):
                dh = max(factorial(k) for k in range(den+2) if factorial(k)**2<=n)
                assert dh == factorial(den)
                Mh = 4*dh*(M*n//(4*dh))
                assert 0<=M*n-Mh<4*dh
                jumps = 237
                sh = Mh*jumps
                for a in (-1,1):
                    y = Q(a,den)
                    xh, th = Mh*y/2, Mh*(1+y/2)
                    assert xh.denominator == 1 and xh%2 == 0 and (Mh+2*xh)%4==0
                    L0 = sh*(th+xh)/th
                    k0 = lcm((sh/th).denominator,(L0/abs(xh)).denominator)
                    for k in (k0,k0*13):
                        assert (k*sh/th).denominator == 1
                        assert (k*L0/abs(xh)).denominator == 1
                        assert k*sh*(th+xh) == k*L0*th
                        assert k*sh/th == k*jumps/(1+y/2)
                        misaligned += int((M*n*y/2).denominator != 1)
                        total += 1
    return total,misaligned


def dilation():
    count = 0
    for j in range(2,70):
        n = 4*(1+j*j)
        for k in range(1,j*j+1):
            r = Q(k,j)
            assert n<=floor(r*(j*n))<=j*j*n
            count += 1
    return count


if __name__=='__main__':
    print(*exact_cusp(),'exact cusp identities and rejected factor-two errors')
    print(slope_checks(),'large-ray majorant checks')
    print(*cover_grids(),'nonnested cover tests and unrounded misalignments')
    print(dilation(),'dilation inclusions')
