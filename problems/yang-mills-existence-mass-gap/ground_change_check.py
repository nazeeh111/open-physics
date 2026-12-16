"""Frequency sums, nonlinear projection and mean charts in a scalar model."""
from itertools import product
from fractions import Fraction as Q
from math import log, sin, sqrt, pi, asinh, exp, fsum
from random import Random


def frequencies():
    cases = bad = 0
    for n, k, m, sigma in product((2, 4, 12, 128, 512), (.5, .7, 1.),
                                  (.0001, .01, .1, 1.), (0., .0001, .1, .7, 2., 4.)):
        b = m*m+sigma*sigma
        om = 2*asinh(sqrt(b/k)/2)
        ds = [b+4*k*sin(pi*j/n)**2 for j in range(n)]
        avg = fsum(sigma/x for x in ds)/n
        bulk = sigma/sqrt(b*(b+4*k))
        assert avg <= bulk+sigma/(b*n)+1e-11
        assert avg <= 1/(2*m*n)+1/(2*sqrt(k))+1e-11
        bad += int(avg > 10)
        # Product over all frequencies is [2 sinh(n omega/2)]^2.
        cost = fsum(log(x/k) for x in ds[1:])/n
        exact = om + (2*log(1-exp(-n*om))-log(b/k))/n
        assert abs(cost-exact) < 1e-10
        cases += 1
    assert bad
    return cases, bad


def projection():
    rng = Random(64992)
    cases = 0
    # Two-site temporal circle. Modes use means and half-differences.
    for m, a, k, c in product((Q(1,5), Q(1,10)), (0, 1, -1, 3),
                              (Q(1,2), Q(1)), (Q(1,2), Q(-1,2))):
        d = m/8
        for _ in range(24):
            b = Q(rng.randrange(-8, 9), 8)
            x, z = [Q(rng.randrange(-8, 9),8)*d for _ in range(2)]
            mean, diff = (x+z)/2, (x-z)/2
            q, u = c*(x*x+z*z)/2, c*(x*x-z*z)/2
            den = 4*k+m*m+a*a
            shifted = diff+a*u/den
            old = (4*k+m*m)*diff*diff+(a*diff+u)**2
            assert old >= den*shifted*shifted
            assert abs(mean+a*q/(m*m+a*a)) <= 2*d
            # The original affine offset b need not be the minimum.
            r_lower = max(Q(0), abs(b)-abs(a)*d-abs(c)*d*d)
            assert (b+a*mean+q)**2 >= r_lower**2
            cases += 1
    return cases


if __name__ == "__main__":
    print("Frequency tests and premature uniformity violations", frequencies())
    print("Exact nonlinear tests", projection())
