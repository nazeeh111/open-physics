#!/usr/bin/env python3
"""Exact controls for ward-gap.tex. No Monte Carlo or continuum inference.

The finite-rank control uses positive spectral measures in heat variables
x = exp(-E) on the grid of integer lags. The free-field argument for arbitrary
continuous lags and a genuine stress tensor is analytic, in the preprint.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def contour():
    # The two branches over z are both covered. v has rational components.
    count = lips = circles = 0
    for r, d, angle in product((2, 5, 13), (1, 2), (Q(3, 5), Q(4, 5), Q(12, 13))):
        rho = r * angle
        gap = {Q(3, 5): Q(4, 5), Q(4, 5): Q(3, 5), Q(12, 13): Q(5, 13)}[angle]
        assert gap * gap == 1 - angle * angle
        b, cap = rho + 2, max(1, d / gap)
        for radius in (1/b, Q(1, 2), Q(3, 4), Q(1), Q(3, 2), b):
            for j in range(-16, 17):
                p = Q(j, 8)
                co, si = (1-p*p)/(1+p*p), 2*p/(1+p*p)
                x, y = rho*(radius-1/radius)*co/2, rho*(radius+1/radius)*si/2
                a, c = rho*(radius+1/radius)*co/2, rho*(radius-1/radius)*si/2
                assert a*a-c*c == x*x-y*y+rho*rho and a*c == x*y
                assert (a*a-x*x)*(a*a+y*y) == rho*rho*a*a
                if abs(x) <= d and abs(y) >= r:
                    assert abs(a) <= d/gap
                    lips += 1
                if radius == b or radius == 1/b:
                    assert abs(a) <= abs(x)+1
                    circles += 1
                count += 1
    assert lips > 0 and circles > 0
    print("annulus:", count, "points,", lips, "outside cross,", circles, "circle points")


def polynomial(nodes):
    c = [Q(1)]
    for x in nodes:
        c = [u-x*v for u, v in zip([0]+c, c+[0])]
    return c


def value(c, x):
    return sum(a*x**i for i, a in enumerate(c))


def test(c, atoms, q):
    # The sign convention is positive for a violation.
    return sum((x-q)*w*value(c, x)**2 for x, w in atoms)


def fixed_grid():
    # n hard spectral atoms support strict positivity of the smaller Gram test.
    # Add a low-energy atom of rigorously invisible weight. The interpolating
    # polynomial of degree n then supplies an explicit normalized violation.
    q = Q(1, 2)
    for n in range(1, 9):
        nodes = [Q(i+1, 2*(n+1)) for i in range(n)]
        hard = [(x, Q(1)) for x in nodes]
        for k in (2, 6, 24, 96):
            y = 1-Q(1, 2**k)
            lagrange = []
            for x in nodes:
                c = polynomial([z for z in nodes if z != x])
                lagrange.append(value(c, y)/value(c, x))
            for j in range(n):
                assert sum(a*x**j for a, x in zip(lagrange, nodes)) == y**j
            # Cauchy-Schwarz gives the hard quadratic form as a majorant for
            # all polynomials of degree < n with the indicated coefficient.
            cost = sum(a*a/(q-x) for a, x in zip(lagrange, nodes))
            weight = 1/(2*(y-q)*cost)
            assert weight > 0 and weight*(y-q)*cost == Q(1, 2)
            c = polynomial(nodes)
            size = sum(map(abs, c))
            c = [u/size for u in c]
            assert sum(map(abs, c)) == 1
            assert test(c, hard, q) == 0
            assert test(c, hard+[(y, weight)], q) > 0
    print("finite heat grid: 32 exact first-violation witnesses")


def branch_series():
    # The coefficients of 1-sqrt(1-x) are positive. Substitution back into
    # its defining equation checks the kernel expansion independently.
    b = [Q(0)]+[Q(comb(2*n, n), (2*n-1)*4**n) for n in range(1, 65)]
    for k in range(1, len(b)):
        assert b[k] > 0
        assert 2*b[k] - sum(b[j]*b[k-j] for j in range(1, k)) == int(k == 1)
    print("positive Laplace-kernel coefficients: 64 exact orders")


if __name__ == "__main__":
    contour()
    fixed_grid()
    branch_series()
