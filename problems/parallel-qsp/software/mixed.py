#!/usr/bin/env python3
"""A finite mixed-model separation. Only exact integer and rational tests.

The paper proves the uniform inequalities between the probes. This file
audits their constants and verifies the three-state contrast by evaluating
a power of a Chebyshev polynomial with rational interval enclosures.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

U = 1 << 100
# Each entry is k, theta, half-angle parameter r, contrast floor, cost floor.
CASES = [(64, Q(19, 1000), Q(7, 900), Q(95, 100), 133),
         (4096, Q(66, 10000), Q(1182, 100000), Q(868, 1000), 325)]


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def cosine(x):
    """Taylor through x^30, with the next term restoring the upper endpoint."""
    require(type(x) is Q and 0 <= x <= 6, "cosine domain")
    lo = sum((-x*x)**i/factorial(2*i) for i in range(16))
    return lo, lo+x**32/factorial(32)


def constants():
    e = sum(Q(1, factorial(j)) for j in range(7))
    require(36 < 5*e**2 and Q(9, 2) < 5*e, "second derivative")
    require(cosine(Q(84, 100))[0] > Q(2, 3), "tangent bound")
    t = Q(11, 8)
    require(cosine(t)[0]*4*t > 1, "serial maximizer")
    require(4*(16*t*t/(1+16*t*t))**2/t < Q(25, 9), "serial price")
    require(cosine(Q(7, 5))[1] < Q(81, 100) and
            cosine(Q(5, 2))[0] > -Q(81, 100), "one-letter bound")
    require(Q(81, 100)**4 < Q(7, 15), "positive contrast")
    require(cosine(Q(26, 5))[1] < Q(1, 2) and
            cosine(Q(78, 125))[1] < Q(82, 100), "negative contrast")
    require(Q(91, 100)**2 < Q(13, 15), "negative price")


def box(lo, hi):
    require(lo <= hi, "interval order")
    return lo*U//1, -((-hi*U)//1)


def power_bounds(q, n):
    """Dimensionless [lo/U,hi/U]^n with even n, or a nonnegative base."""
    lo, hi = q
    require(lo <= hi and (lo >= 0 or n % 2 == 0), "power inputs")
    a = 0 if lo <= 0 <= hi else min(abs(lo), abs(hi))
    b = max(abs(lo), abs(hi))
    v = U**(n-1)
    return a**n//v, -((-b**n)//v)


def mean(x, a, k):
    """Bound x^k T_128(a x)^(2k) by seven exact Chebyshev doublings."""
    require(0 <= x[0] <= x[1] <= U, "state outside interval")
    y = (x[0]*a//1, -((-x[1]*a)//1))
    for _ in range(7):
        lo, hi = power_bounds(y, 2)
        y = (2*lo-U, 2*hi-U)
    z = power_bounds(y, 2*k)
    v = power_bounds(x, k)
    return Q(z[0]*v[0], U**2), Q(z[1]*v[1], U**2)


def instance(k, theta, r, contrast, floor):
    a = (1-r*r)/(1+r*r)
    b = 2*r/(1+r*r)
    require(0 < a < 1 and a*a+b*b == 1, "involutory block")
    # pi>3.14, so cos(pi/128)<cos(3.14/128)<a. An extremum is accessible.
    require(cosine(Q(314, 12800))[1] < a, "common maximum")
    require(Q(65, 10000) <= theta <= Q(1, 50), "probe range")
    require((Q(5, 2)*Q(3, 22)**2)**2 < theta/3, "small-degree price")
    states = []
    for mult in [22, 25, 28]:
        x = box(*cosine(theta*mult/25))
        y = U-x[1], U-x[0]
        left, right = mean(x, a, k), mean(y, a, k)
        states.append((left[0]+right[0], left[1]+right[1]))
    minimum = states[1][0]-(states[0][1]+states[2][1])/2
    require(minimum > contrast, "target contrast")
    # Cost of the same functional on the three rank-two means.
    rho = 4*(1-cosine(theta*28/25)[0])
    charge = Q(isqrt((theta*U**2)//3)+1, U)+rho
    bound = (minimum-Q(1, 50))**2/charge**2
    require(bound > floor > 129, "strict separation")
    return a, b, states, minimum, charge, bound


def main():
    constants()
    for case in CASES:
        a, b, states, minimum, charge, bound = instance(*case)
        print("k", case[0], "reflection row", a, b, "direct cost", 129)
        print("rank-two means enclosed, endpoints in millionths",
              [(x*10**6//1, -((-y*10**6)//1)) for x, y in states])
        print("contrast >", case[3], "functional norm <",
              Q(1+charge*10**6//1, 10**6), "mixed cost >", case[4])


if __name__ == "__main__":
    main()
