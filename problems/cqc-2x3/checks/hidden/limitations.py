"""Test the limitation with only rational upper and lower bounds."""
from fractions import Fraction as F
from math import isqrt


def root_bounds(x):
    n = 10**15
    a = isqrt(n*n*x.numerator//x.denominator)
    lo, hi = F(a, n), F(a+1, n)
    if not (0 <= lo <= hi and lo*lo <= x < hi*hi):
        raise ArithmeticError
    return lo, hi


def upper(r, p, q):
    s = p+q
    if not (0 < s < 1 and F(1, 3) <= r <= 1):
        raise ValueError
    f = sum(s**i/(2*i+1) for i in range(31))
    top = f + s**31/(63*(1-s))
    da, db = root_bounds(p*(1-p))
    ea, eb = root_bounds(r*q*(1-q))
    w = top*(1-p+r*(1-q))+(1/(1-s)-f)/s*max((da-eb)**2, (db-ea)**2)
    v = 3*(1+r)/2-root_bounds(3*r)[0]
    return (w+v-r)/2


def check():
    for t, p, q, cap in [(4104, 4070, 1449, F(966119, 10**6)),
                         (7249, 3432, 2345, F(999999, 10**6))]:
        v = upper(F(t, 10000), F(p, 10000), F(q, 10000))
        if not v < cap:
            raise ArithmeticError(v)
        print("crossed ratio", F(t, 10000), "upper bound <", cap)


if __name__ == '__main__':
    check()
