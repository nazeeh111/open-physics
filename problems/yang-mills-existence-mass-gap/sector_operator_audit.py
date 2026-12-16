"""Finite checks for the field envelope comparison and its exponents."""
from fractions import Fraction as Q
from math import ceil, exp, sqrt, log


def clip():
    # Diagonal model of a spectral cutoff with exact rational vectors.
    tests = 0
    for k in range(1, 40):
        for z in range(k, k+8):
            y = [Q(j*j) for j in range(1, z+1)]
            p = [Q(j <= k*k) for j in y]
            v = [Q(1, 1+i) for i in range(z)]
            aa = sum((p0*y0*v0)**2 for p0,y0,v0 in zip(p,y,v))
            assert aa == sum(p0*y0**2*v0**2 for p0,y0,v0 in zip(p,y,v))
            assert aa <= sum(y0**2*v0**2 for y0,v0 in zip(y,v))
            tests += 1
    return tests


def estimates():
    for n in range(1, 121):
        h = 8*n
        # After dividing by exp(-h), the remainder in bands j>=2
        # has geometric ratio <= (4/3)^n exp(-h).
        assert 3*(3*exp(-8))**n/(1-(4*exp(-8)/3)**n) < .125
        assert (2*(exp(-h)+.125))**2 < .25
        # Constants setting the radius and log budgets.
        assert (1+2*(sqrt(n)+1/1024))**3 < 30*n**1.5
    for u in range(1, 5001):
        n = ceil(u**.4)
        assert n**1.5 <= 3*u**.6
        assert u/n <= 1.00001*u**.6
        assert n*log(n+2) <= 1.5*n**1.5
    return 5120


if __name__ == "__main__":
    print(clip(), estimates())
