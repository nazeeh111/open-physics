"""Finite independent checks for the compact null average estimates.

Rational controls exercise the cone geometry, cancellation example,
Maxwell normalization and critical profile. Numerical quadratures
compare two expressions for the transforms and bounds. They do not
verify an infinite limit, operator hypothesis or interacting gap.
"""
from fractions import Fraction as Q
from itertools import product
from math import atan, cos, cosh, exp, factorial, isclose, log, pi, sin, sqrt, tan
from cmath import exp as cexp


def simpson(f, a, b, n=2000):
    assert n > 0 and n % 2 == 0
    h = (b-a)/n
    g = sum((2 + 2*(i % 2))*f(a+i*h) for i in range(1, n))
    return (f(a)+g+f(b))*h/3


def geometry():
    total = 0
    for i, j, k, N in product(range(1, 9), range(1, 9), range(4), (3, 7, 13)):
        U, V = Q(i, 3), Q(j, 5)
        x, y = U/N, V
        mass2 = x*y*k/3
        E, p = (x+y)/2, (y-x)/2
        assert E-p == x and E+p == y
        perp2 = E**2-p**2-mass2
        assert perp2 == x*y-mass2 and perp2 >= 0
        assert E >= (x+mass2/x)/2
        assert (U+V)**2/2-(U-V)**2/2 == 2*N*x*y
        if mass2 > 0:
            assert 1-(E**2-p**2-perp2)/mass2 == 0
        if x <= 1:
            r = max(Q(1), mass2/x)
            assert (x+mass2/x)/2 <= r
            assert (2*r)**2-mass2 >= 3*r*r
        total += 1
    return total


def maxwell():
    # Integrate the energy-density polynomial over the transverse shell
    # variable. The direct shell and its light-cone polynomial agree.
    for a, b in product(range(1, 12), repeat=2):
        x, y = Q(a, 3), Q(b, 5)
        E = (x+y)/2
        scaled = (E**6-(E**2-x*y)**3)/(3*16*120)
        assert scaled == (x*y**5+Q(10, 3)*x**3*y**3+x**5*y)/30720
    j = Q((2**4*factorial(4))**2, 2*4)
    assert j == 18432 and j/6/256 == 12 and j/6/256/120 == Q(1, 10)
    # Compare the normalized diameter transform at integer Bessel index
    # with the beta weight by a direct substitution t=sin(w).
    for w in (.1, .35, 1.5, 3., 5., 8., 11.):
        exact = sum((-w*w/4)**k*factorial(4)
                    / (factorial(k)*factorial(k+4)) for k in range(45))
        numeric = simpson(lambda a: cos(a)**8*cos(w*sin(a)), 0., pi/2)
        numeric /= simpson(lambda a: cos(a)**8, 0., pi/2)
        assert isclose(exact, numeric, rel_tol=1e-9, abs_tol=1e-11)
    return 121, 7


def compact():
    # Differentiate the tilted-sphere density by its nonnegative series
    # and integrate. This includes the two endpoint masses.
    def inside(t, a, b):
        z = a*a*(b*b-t*t)/4
        total = 1.
        for j in range(22, 0, -1):
            total = 1. + total*z/(j*(j+1))
        return a*a*b*total/2

    total = 0
    for a, b, s in product((.1, 1., 3., 7.), (.25, .5, .99),
                           (0., .1, 1., 3., 7., 9., 12.)):
        val = cos(b*s)+simpson(lambda x: cos(s*x)*inside(x, a, b), 0., b, 1600)
        model = cosh(b*sqrt(a*a-s*s)) if s <= a else cos(b*sqrt(s*s-a*a))
        assert isclose(val, model, rel_tol=2e-9, abs_tol=2e-9)
        total += 1
    for R in range(4, 101):
        b = 1-Q(3, R)
        assert (b+Q(1, R))**2 + Q(1, R) < 1
    return total


def slit():
    # Fold the boundary of the vertical strip. A signed tilted pair and
    # several nonvanishing characteristic functions probe Jensen's sign.
    for a, w in product((.25, .5, 1., 3.), (.51, .6, .9, 1.6)):
        v = simpson(lambda t: log(abs(w+(1-w)*cexp(1j*a/cos(t)))),
                    0., pi/2-1e-4, 20000)*2/pi
        assert v >= -a-.002
    # Critical logarithmic cost from the shifted slit. Here
    # int_0^infty dq/((1+q^2)*sqrt(q^2+epsilon^2)) equals
    # atanh(sqrt(1-epsilon^2))/sqrt(1-epsilon^2).
    for e in (.01, .03, .07, .18):
        y = sqrt(1-e*e)
        exact = log((1+y)/(1-y))/(2*y)
        val = simpson(lambda t: cos(t)/sqrt(sin(t)**2+e*e*cos(t)**2),
                      0., pi/2, 8000)
        assert isclose(val, exact, rel_tol=1e-10)
    return 20


def coefficients():
    values = [0, 3, 3, 7, 53, 55, 72, 99, 100]
    last = 0
    w = []
    for j, a in enumerate(values):
        w.append((Q(1, 2**j), Q(a-last, 2)))
        last = a
    for p in (Q(k, 512) for k in range(1, 513)):
        score = sum(c*max(0, 1-p/t) for t, c in w)
        ceiling = max(a for j, a in enumerate(values) if Q(1, 2**j) >= p)
        assert 2*score <= ceiling
    for R in (10**4, 10**6, 10**8):
        e, c = 6/sqrt(R), .19
        term = c/pi*log((1+e)/(2*e))
        assert abs(2*term - c/pi*log(R)) <= 2*c/pi*log(12)
        assert 2*c/(pi*e)-e*(R-3)/2 < -sqrt(R)
        for p in (.0003, .003, .03, .3, 3., 30.):
            value = 2*c/pi*(atan(1/p)-atan(e/p))/p
            assert 0 <= value < c/p
    return 512, 18


if __name__ == "__main__":
    print("Rational cone and shell tests", geometry())
    print("Maxwell normalization and diameter transforms", maxwell())
    print("Positive compact measure checks", compact())
    print("Slit inequalities and harmonic weights", slit())
    print("Triangle and critical coefficients", coefficients())
    print("Finite diagnostics only. No spectral gap is inferred.")
