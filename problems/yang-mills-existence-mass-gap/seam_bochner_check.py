"""Finite rational sign and scale checks for the weighted seam formula."""

from fractions import Fraction as F
from itertools import product


def bochner():
    # Scalar totals for E tr(H C), E a, E a^2, E |Pi L U|^2.
    count = 0
    for s, hc, a, v, p in product(range(1, 7), repeat=5):
        s = F(s, 7)
        a2 = a*a+v
        hessian = p+a2+hc-a/s
        dc = hessian-a2-2*hc+F(v, 2)
        assert a+s*dc == s*(p+F(v, 2)-hc)
        count += 1
    print("Weighted signs:", count)


def scales():
    count = 0
    for n, l, b in product(range(4, 13), range(2, 11), range(1, 7)):
        t = F(1, n)
        beta = F(b, 2)
        prec = beta/(t*(1-t))
        weight = 1/(2*l*t*(1-t))
        assert 8*beta*weight/(2*prec) == F(2, l)
        h = F(1, l**2)
        s0 = t*(1-t)*h*h/(1+beta)
        assert h**(-3)*(prec*s0)**2 <= h
        count += 1
    print("Fisher coefficients and cutoff powers:", count)


if __name__ == "__main__":
    bochner()
    scales()
