"""Finite controls on the positive interval and dilute activation proof."""
from fractions import Fraction as Q
from math import log, exp, sin
from itertools import product


def signed():
    a, b = Q(1, 5), Q(4, 5)
    tests = 0
    for j in range(1001):
        x = Q(j, 100)
        y = (x-a)*(b-x)*(1+x)**2
        assert y <= (2 if a < x < b else 0)
        tests += 1
    return tests


def H(x):
    return -x*log(x)-(1-x)*log(1-x) if 0 < x < 1 else 0.


def rare():
    tests = 0
    for j, n, k in product(range(2, 19), range(5), range(17)):
        p = 2.**(-j)
        q0, q1 = n*p*p/4, k/16
        q = p*q1+(1-p)*q0
        info = H(q)-p*H(q1)-(1-p)*H(q0)
        assert info >= p*q1*log(1/p)-2*p-1e-12
        tests += 1
    return tests


def raised():
    # In units giving energy log 2, B=e_10 and F=BB*. Reversing F
    # gives a false-positive probability converging to one.
    count = 0
    for j in range(4, 29):
        r = Q(1, 2**j)
        q0 = r/(1+r)
        W = 1/(1+r)
        assert q0 == r*W and W > Q(9, 10)
        for b in (.001, .01, .1):
            q1 = q0 + (W-q0)*sin(b)**2
            assert q1 >= .98*b*b*float(W)
            assert log(2)*(q1-q0) <= b*b*float(W)*log(2)
            count += 1
    return count


if __name__ == "__main__":
    print(signed(), rare(), raised())
