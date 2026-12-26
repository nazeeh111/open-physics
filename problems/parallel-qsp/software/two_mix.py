#!/usr/bin/env python3
"""Exact checks of the two mixed comparisons, with two different serial charges."""
from fractions import Fraction as Q
from math import comb, ceil, isqrt

PROBES = (4, 8, 13, 17, 20)
WEIGHTS = (-210, -87, 6, -1285, 2647)
NODES = ((60,), (60, 30), (60, 47, 46), (60, 51, 52, 17))
WORDS = tuple((a, b) for b in range(3) for a in range(5-2*b))


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def depth(a, b):
    return 2 if b else (a+1)//2


def dual(a, b, p):
    # x^(2a+1) T_2(x)^(2b) = x 2^(-a) (1+z)^a z^(2b), z = 2x^2-1.
    v = (Q(1), (1+p)/2, -p, 2*p, p)
    return sum(comb(a, i)*v[i+2*b] for i in range(a+1))/2**a


def capped():
    # Prices sqrt(1+d) for either p=sqrt(3) or p=1 with all prices one.
    # Linear functions of p can be bounded by their endpoint values.
    for p in (Q(1), Q(7, 4)):
        for a, b in WORDS:
            y = abs(dual(a, b, p))
            d = depth(a, b)
            check((y <= p if d == 2 else y*y <= (1 if p == 1 else 1+d)),
                  "capped word price")
    # For the weighted d=1 constraint the price is fixed throughout.
    # Check tightness of the displayed primal formula.
    for p in (Q(1), Q(7, 4)):
        for a, b, want in [(0,0,1), (0,1,-p), (2,1,p), (0,2,p)]:
            check(dual(a,b,p) == want, "wrong signed support")
        check((2+p)/3 + 2*(1-p)/3/2 == 1 and
              (2+p)/3 - 2*(1-p)/3 == p, "odd cubic action")
    # The identity is of bidegree (4,4) in (t,z). Check on a full grid.
    for t in range(5):
        for z in range(5):
            y = Q(z+1, 2)
            expanded = ((1-2*t)*z**4 + 8*t*y*y*z*z + (6*t*t-2*t)*z*z
                        + 2*t**3*(2*z-1) + t**4 + 2*t**3)
            check(expanded == (z+t)**4, "primal identity")
    t = Q(1,9)
    amp = 1 + 4*t*(1-3*t)/(1+t)**4
    empty = (t**4+2*t**3)/(1+t)**4
    check(amp == Q(1493,1250) and empty == Q(19,10000), "capped example")
    check(ceil(73780*amp**2) == 105254, "Hoeffding ceiling")
    unit = 10**15
    a = isqrt(3*unit*unit)
    lo, hi = [(empty+Q(j,unit)*(amp-empty))**2 for j in (a,a+1)]
    check(Q("4.27402114") < lo < hi < Q("4.27402115"), "weighted price")
    return amp


def unrestricted(weights=WEIGHTS):
    # Charge 1+d on a serial contraction of degree at most d.
    check(len(weights) == 5 and all(type(i) is int for i in weights), "weights")
    samples = list(zip((Q(i,20) for i in PROBES), weights))

    def L(f):
        return sum(w*f(x) for x,w in samples)

    moments = [L(lambda x: x*(2*x*x-1)**i) for i in range(5)]
    m = moments[4]
    check(m > 0, "normalization")
    for j, row in enumerate(NODES):
        z = [Q(i,60) for i in row]

        def basis(x, u):
            v = x/u
            for a in z:
                if u != a:
                    v *= (x*x-a*a)/(u*u-a*a)
            return v

        coeff = [L(lambda x: basis(x, u)) for u in z]
        for k in range(j+1):
            check(sum(c*u**(2*k+1) for c,u in zip(coeff,z)) == L(lambda x: x**(2*k+1)),
                  "odd interpolation")
        check(3*sum(map(abs,coeff))**2 <= (2*j+2)*m*m, "serial interpolation price")
    check(3*sum(map(abs,weights))**2 <= 9*m*m, "serial tail")
    for a,b in WORDS:
        price = L(lambda x: x**(1+2*a)*(2*x*x-1)**(2*b))
        check(3*price**2 <= (1+depth(a,b))*m*m, "parallel price")
    for s in (-1,1):
        check(3*sum(max(s*w,0)*x for x,w in samples)**2 <= 4*m*m, "parallel tail")
    diff = [comb(4,j)*(moments[4-j]-m) for j in range(1,5)]
    check(diff[0]>0 and max(diff[1:])<0, "monotone divided difference")
    check(sum(c*Q(1,12)**j for j,c in enumerate(diff))>0, "whole parameter range")
    t = Q(1,25)
    ratio = L(lambda x: x*((2*x*x-1+t)/(1+t))**4)/m
    check(Q("3.00509") < 3*ratio**2 < Q("3.00510"), "illustrative lower bound")
    return 3*ratio**2


if __name__ == "__main__":
    print("optimal capped amplitude at t=1/9", capped())
    print("unlimited-depth weighted lower bound at t=1/25", unrestricted())
