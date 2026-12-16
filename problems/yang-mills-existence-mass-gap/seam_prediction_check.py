"""Exact residual and Gaussian calibration of matched common-seam estimates."""

from fractions import Fraction as F
from itertools import product


def gaussian():
    count = 0
    for n in range(3, 20):
        for r, sig in product((F(i, n) for i in range(1, n)), (F(1, 3), F(1), F(5, 2))):
            d = 1-r
            beta = r/(sig*sig*(1-r*r))
            anti = sig*sig*d
            h = sig*d
            assert beta*h*h == r*d/(1+r)
            assert 1/(1/(sig*sig*(1+r))+2*beta) == anti
            for l in range(6):
                s = l*beta/5
                g = 1/(1/(sig*sig*(1+r))+2*s)
                p = g/sig
                c = (g-anti)/2
                v = c/(sig*sig)
                residual = h-2*g*s*h
                assert residual == p*d/(1+r)
                assert v == (beta-s)*h*h/(1-2*(beta-s)*h*h/d)
                assert (p-h)**2 == 4*v*c
                assert p*p == (d/2+v)*(4*c+2*h*h/d)
                count += 1
    print("Exact Gaussian time points:", count)


def residual():
    count = 0
    for a, b, c in product(range(4), range(-3, 4), range(4)):
        if a*c < b*b:
            continue
        for x, y, i, j in product(range(-1, 2), repeat=4):
            u, v = a*x+b*y, b*x+c*y
            assert 2*(i*u+j*v)-2*(u*u+v*v) == (i*i+j*j-(i-2*u)**2-(j-2*v)**2)//2
            count += 1
    print("Exact matrix residual controls:", count)


if __name__ == "__main__":
    gaussian()
    residual()
