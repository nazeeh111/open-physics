"""Finite controls for Gaussian lines and a Wilson transfer matrix.

These rational and floating-point checks concern finite algebraic
steps and the applicability of test functions. They do not certify
a spectral bound under the physical limit.
"""
from fractions import Fraction as F
from itertools import product
import math


def moments():
    count = 0
    for x, y, s, u, g in product(range(-2, 3), range(-2, 3), range(1, 4),
                                 (F(-2, 3), F(3, 5)), (F(1, 8), F(-3, 10))):
        eps = F(1, 7)
        observation = eps*u*x+g
        yp, sp = y+observation*u, s-eps*u*u
        assert yp+sp*x == y+s*x+g*u
        assert (yp*x+sp*x*x/2)-(y*x+F(s*x*x, 2)) == observation*u*x-eps*(u*x)**2/2
        assert sp > 0
        count += 1
    print("Gaussian splits:", count)


def mask():
    # Under the uniform signs on a square, sum of edge observations
    # reveals its gauge-invariant product only in the presence of
    # a completed circuit. Check the strict projection gain.
    tests = zero = positive = 0
    for weights in product((1, 2, 4), repeat=4):
        numerator = {1: F(0), -1: F(0)}
        denom = {1: F(0), -1: F(0)}
        for signs in product((-1, 1), repeat=4):
            label = math.prod(signs)
            p = math.prod(F(w if s > 0 else 1, 1) for w, s in zip(weights, signs))
            score = sum(int(w > 1)*s for w, s in zip(weights, signs))
            numerator[label] += p*score
            denom[label] += p
        gap = numerator[1]/denom[1]-numerator[-1]/denom[-1]
        if 1 in weights:
            assert gap == 0
            zero += 1
        else:
            assert gap > 0
            positive += 1
        tests += 1
    print("Projected orbit tests:", tests, "forests:", zero, "cycles:", positive)


def gaussian_line():
    cases = 0
    for n in range(3, 47):
        for k in range(1, n):
            q = F(k, 2*n)
            r = q/(1-q)
            c = q/(1-2*q)
            assert c/(1+c) == r and r+c*r == c
            assert (1-r)*(1+c) == 1
            cases += 1
    print("Sharp scalar calibration:", cases)


def sign_bound():
    cases = 0
    for a in range(1, 70):
        for j in [64*a*a, 72*a*a, 128*a*a]:
            assert (F(3*j, 4)-2*a)**2 >= F(j*(j+2*a*a), 4)
            assert (j+2*a)**2 <= 4*j*(j+2*a*a)
            assert 64**2 * j >= 32**2*(j+2*a*a)
            cases += 1
    print("Forest and signal sizes:", cases)


if __name__ == "__main__":
    moments()
    mask()
    gaussian_line()
    sign_bound()
