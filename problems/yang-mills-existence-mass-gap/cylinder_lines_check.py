"""Checks for stationary Gaussian decomposition and coincidence constants."""

from fractions import Fraction as F
from itertools import product, permutations
from math import exp, pi, sqrt, log


def transport():
    # A centered law with finitely many atoms in two dimensions.
    # Check the support split, atom bound and diagonal mass inequality.
    count = 0
    pts = ((1, 0), (-2, 0), (0, 3), (0, -1))
    for s in range(1, 12):
        p0 = [2*s, s, 3, 9]
        p = [F(x, sum(p0)) for x in p0]
        lengths = [abs(x)+abs(y) for x, y in pts]
        assert all(sum(x*y for x, y in zip(p, d)) == 0 for d in zip(*pts))
        mean = sum(x*y for x, y in zip(lengths, p))
        for order in permutations(range(4)):
            # doubled integer mass units implement the half shift
            slots = [j for j in order for _ in range(2*lengths[j]*p0[j])]
            assert len(slots) % 2 == 0
            marg = [F(0)]*4
            cost, mix = F(0), F(0)
            for i, j in enumerate(slots):
                k = slots[(i + len(slots)//2) % len(slots)]
                assert k != j
                a, b = lengths[j], lengths[k]
                tau = mean*(F(1, a)+F(1, b))/(2*len(slots))
                marg[j] += tau*F(b, a+b)
                marg[k] += tau*F(a, a+b)
                cost += mean/F(len(slots)*(a+b))
                mix += tau*F(2*a*b, (a+b)**2)
            assert marg == p
            assert cost == mix <= 1-sum(x*x for x in p)
            count += 1
    print("Exact centered-mixture couplings:", count)


def rearrangement():
    seq = [1, 2, 3, 6, 7, 11]
    minimum = sum(F(1, x+y) for x, y in zip(seq, reversed(seq)))
    strict = 0
    for perm in permutations(seq):
        value = sum(F(1, x+y) for x, y in zip(seq, perm))
        assert value >= minimum
        strict += (value > minimum)
    print("Strict nonminimal rank pairings:", strict)


def eigen():
    count = 0
    for n in range(2, 32):
        for j in range(1, n):
            r = F(j, n)
            d = (1-r)/(1+r)
            for x in (-1, F(-1, 2), 0, F(1, 2), 1):
                profile = (1-r*r)/(1+r*r-2*r*x)
                assert profile/d-1 == 2*r*(1+x)/(1+r*r-2*r*x)
                assert profile >= d
                if x == 1:
                    assert profile/d-1 == 4*r/(1-r)**2
                count += 1
    print("Transfer frequencies:", count)


def gauss():
    # A midpoint rule for the R=1 exact radial collision constant.
    # The quantile of the size-biased radial law is Rayleigh.
    m = 4096
    v = 0.0
    for i in range(m):
        s = (i+0.5)/m
        v += 1/(sqrt(-2*log(s))+sqrt(-2*log(1-s)))
    v *= sqrt(2/pi)/m
    assert 1/pi < v < 0.5
    print("Numerical one-coordinate collision lower fraction:", round(v, 6))
    for r in range(1, 13):
        for i in range(1, 13):
            w = 1+i/r
            t = 1/w
            a = (t-1-log(t))/2
            z = (1/t-1)/2
            assert abs((log(1+2*z)/2-a)/z-t) < 1e-12
    print("Exponential-rate stationary-point comparisons:", 144)


if __name__ == "__main__":
    transport()
    rearrangement()
    eigen()
    gauss()
