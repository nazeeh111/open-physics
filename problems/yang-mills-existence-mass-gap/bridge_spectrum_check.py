"""Scalar endpoint, covariance and Gaussian controls for the bridge comparison."""

import cmath
import math
from fractions import Fraction as Q


def check_threshold():
    r = Q(7, 8)**3
    c = r*r/(512*(1-r)*(2-r))
    assert c == Q(117649, 512*169*681)
    assert c > Q(1, 512)


def check_spectrum():
    count = zeros = strict = 0
    for n in (5, 8, 19, 27):
        for j in range(-(n-1)//2, (n-1)//2+1):
            t = 2*math.pi*j/n
            if abs(t) >= math.pi:
                continue
            z = cmath.exp(1j*t)
            s = math.sin(t)/t if t else 1
            for h in range(1, 13):
                u = h/13
                k = z.conjugate()*u*(1-z*u)/(1-z.conjugate()*u)
                y = s*u*(1-u*u)/abs(1-z*u)**2
                w0 = s*u/(1-z*u)
                w1 = z*z*w0+z*s
                assert abs(w1*u-z*w0) < 1e-12
                assert abs(k*(w1-w0)-u*s) < 1e-12
                mean = (w1-w0-1)/(2j*t) if t else w0+0.5
                assert abs(2*(k*mean).real-y) < 1e-11
                single = (1-u*u)/abs(1-z*u)**2
                geom = (1+z*u)/(1-z*u)
                assert abs(single-geom.real) < 1e-11
                # The exact additive Gaussian ratio at nonzero frequency
                # is missing the sinc penalty of the general upper bound.
                exact = u+1/u-2*math.cos(t)
                upper = (1-u*u)/y
                assert abs(exact-s*upper) < 1e-11
                if j:
                    assert exact < upper
                    strict += 1
                else:
                    zeros += 1
                count += 1
    print(count, "endpoint and covariance controls,", zeros,
          "sharp Gaussian zero modes,", strict, "strict nonzero modes")


if __name__ == "__main__":
    check_threshold()
    check_spectrum()
