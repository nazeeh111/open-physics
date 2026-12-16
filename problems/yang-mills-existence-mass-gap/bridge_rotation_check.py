#!/usr/bin/env python3
"""Exact SU(2) controls on simultaneous endpoint rotations of one bond."""
from fractions import Fraction as F
from itertools import product


def qmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def check():
    units = [(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1),
             (F(1,2),)*4, (F(3,5), 0, 0, F(4,5))]
    tangents = [(0,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1),
                (0,2,3,1), (0,1,-1,0)]
    count = wrong = equal = 0
    for x, y, a, b in product(units, units, tangents, tangents):
        assert dot(x,x) == dot(y,y) == 1
        # Second derivative of <x, exp(t*a) y exp(-t*b)> at t=0.
        c = -(dot(a,a)+dot(b,b))*dot(x,y)-2*dot(x,qmul(qmul(a,y),b))
        cap = 2*(dot(a,a)+dot(b,b))
        assert abs(c) <= cap
        if c == -cap and cap:
            equal += 1
        if c < -sum((i-j)**2 for i,j in zip(a,b)):
            wrong += 1
        count += 1
    assert wrong and equal
    print("Endpoint Hessians, failed difference bounds, lower equalities:", count, wrong, equal)


if __name__ == "__main__":
    check()
