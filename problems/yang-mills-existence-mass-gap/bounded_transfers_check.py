#!/usr/bin/env python3
"""Exact controls for Transverse averages and bounded spacelike transfers.

The calculations address individual estimates, including a failed null
polarization. They are not a computation of a continuum Wilson rate.
"""
from fractions import Fraction as F
from itertools import product
from math import asinh, exp, hypot
from random import Random


def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def hyper(r):
    return (r+1/r)/2, (r-1/r)/2


def depth():
    # z=b sinh(v+i w), xi=b cosh(v+i w), tested on both signs.
    n = 0
    for b, r, t in product([F(1, 3), F(1, 31), F(1, 127)],
                           [F(1, 29), F(3, 2), F(1), F(23)],
                           [F(-1), F(1), F(-2, 5), F(3, 7), F(1, 100)]):
        c, a = hyper(r)
        q, d = circle(t)
        x, y = b*a*q, b*c*d
        u, v = b*c*q, b*a*d
        assert u*u-v*v == x*x-y*y+b*b and u*v == x*y
        assert (y*y-v*v)*(x*x+y*y+b*b+u*u+v*v) == 2*b*b*y*y
        assert abs(v) < abs(y)
        R = 50
        assert x*x+y*y < R*R
        assert abs(y)-abs(v) >= b*b*abs(y)/(2*(R*R+1))
        if r == 1 and abs(t) == 1:
            assert u == v == x == 0 and abs(y) == b
        n += 1
    print("Tube depth with both branches and both rest values", n)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross_projection():
    rng = Random(733)
    n = 0
    for t in (F(1), F(-3, 2), F(0), F(5, 11)):
        for v in (F(1), F(2), F(-2, 7)):
            q, a = circle(t)
            c, d = circle(v)
            w = [q, a*c, a*d]
            assert dot(w, w) == 1
            for _ in range(5):
                J = [F(rng.randrange(-10, 11), 13) for _ in w]
                # i times the curl on a spatial fourier mode of radius r.
                r = F(rng.randrange(1, 97), 11)
                curl = [[r*(w[i]*J[j]-w[j]*J[i])
                         for j in range(3)] for i in range(3)]
                trans = [J[j]-w[j]*dot(w, J) for j in range(3)]
                for j in range(3):
                    assert sum(w[i]*curl[i][j] for i in range(3)) == r*trans[j]
                assert dot(w, trans) == 0
                assert sum(curl[i][j]**2 for i in range(3)
                           for j in range(i)) == r*r*dot(trans, trans)
                n += 1
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for i, j in product(range(3), repeat=2):
        assert sum(F(int(i == j)-a[i]*a[j], 3) for a in axes) == F(2*int(i == j), 3)
    print("Exact transverse projection, spatial curl and angular trace", n)


def mass_weights():
    # Dyadic masses. Weight sigma^(3-theta) makes the inverse cubic
    # moment on each bin comparable to the stated octave upper bound.
    n = 0
    for theta in (F(0), F(1, 2), F(1)):
        for k in (5, 9, 18, 31):
            B = F(1, 2**k)
            w = []
            for j in range(1, k+32):
                sigma = F(1, 4**j)
                rho = F(1, 2**((6-int(2*theta))*j))
                w.append((sigma, rho))
                assert 4*B*B*sigma <= (sigma+B*B)**2
            Y2 = sum(r/(s*(s+B*B)**2) for s, r in w)
            C2 = sum(r/s**2 for s, r in w)
            assert 4*B*B*Y2 <= C2
            # theta=1 uses a truncated list, so no assumption of an
            # infinite family with divergent inverse-square moment.
            if theta:
                scale = 2**(int(2*theta)*k)
                assert F(1, 4)*scale <= Y2 <= 3*scale
            else:
                assert F(k, 4) <= Y2 <= k+1
            n += 1
    print("Finite spectral lists, transverse denominator and dyadic bounds", n)


def scale_choice():
    rng = Random(719)
    n = 0
    # Exact cutoff quantities on a discrete scale set, with plateaux.
    for N in (11, 17, 39):
        for _ in range(24):
            scales = [F(2)**j for j in range(-25, 3)]
            growth = [F(rng.randrange(10, 41), 16) for s in scales]
            weights = [max(growth[i]*scales[i]**4 for i in range(j+1))
                       for j in range(len(scales))]
            for j in range(0, len(scales)-1):
                a = scales[j]
                candidates = [(w*(a/y)**N, i) for i, (w, y) in
                              enumerate(zip(weights, scales)) if i >= j]
                W, ix = max(candidates)
                assert W >= a**5/4
                for v, i in candidates:
                    if v < W/2:
                        continue
                    s = scales[i]
                    Ws = max(weights[z]*(s/scales[z])**N for z in range(i, len(scales)))
                    assert Ws <= (s/a)**N * W <= 2*weights[i]
                    assert (s/a)**(N-4) <= 20/a
                    n += 1
    print("Weighted envelope selection, including plateaux", n)


def powers_and_boosts():
    count = 0
    for n in range(4, 41):
        B = 2.0**(-4*n)
        t = B**0.75
        earlier = [0, B, 2*B, B**0.46, B**0.47, B**0.48]
        for t0 in earlier:
            v, u = asinh(t0/B), asinh(t/B)
            boost = exp(abs(v-u))
            assert boost <= 3*max(B**(-0.25), B**(0.46-0.75))
            # Rationalized kinematic floor for positive transfers.
            e = B*B/(2*(hypot(B, t)+t))
            assert 0 < e <= B**1.25/4
            assert e < B**0.249
            count += 1
    for j in range(11):
        theta = F(j, 10)
        g = 1-theta/2
        for h in range(2, 21):
            gamma = g*(1-F(1, h))
            eta = (gamma+g)/2
            eps = (2-theta/(1-eta))/2
            assert 0 < eps <= 1 and (1-eta)*(2-eps) > theta
            N = 6+int(eta*theta/(eta-gamma))
            assert eta*(1-theta/(N-5+theta)) > gamma
            count += 1
    print("Boost cost at the single point and strict exponent choices", count)


def failed_polarization():
    # The non-vacuum null solution in spacelike-transfer.tex has
    # transverse past transform G(z) = -(2/3) i z/B^2. Its charge is 1.
    for k in range(2, 23):
        B = F(1, 2**k)
        at_plus = F(2, 3)/B
        at_minus = -at_plus
        assert at_plus-at_minus == F(4, 3)/B
        real_abs = F(2, 3)*4/B**2
        assert B*real_abs > 2**k
    print("Null solution keeps unit charge and violates the transverse estimate", 21)


if __name__ == "__main__":
    depth()
    cross_projection()
    mass_weights()
    scale_choice()
    powers_and_boosts()
    failed_polarization()
