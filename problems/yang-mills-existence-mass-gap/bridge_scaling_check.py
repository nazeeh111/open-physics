"""Exact coefficient checks and two-state calibration for the bridge argument."""

from fractions import Fraction as F
from itertools import product


def log_interval(x, n=24):
    """Rational enclosures from 2 arctanh((x-1)/(x+1))."""
    q = (x - 1) / (x + 1)
    assert abs(q) < 1
    val = 2 * sum(q**j / j for j in range(1, 2 * n, 2))
    err = 2 * abs(q) ** (2 * n + 1) / ((2 * n + 1) * (1 - q**2))
    return val - err, val + err


def check_binary():
    a, b = F(1, 2), F(1, 16)
    w = 1 + a * a * b * b
    lo = hi = norm = F(0)
    for x, y, z in product((-1, 1), repeat=3):
        p = (1 + a*x)*(1 + b*x*z)*(1 + b*y*z)*(1 + a*y)/(8*w)
        ratio = ((1 + a*x)*(1 + a*y)*w /
                 ((1 + a*b*z)**2*(1 + a*a*x*y)))
        lower, upper = log_interval(ratio)
        norm += p
        lo += p * lower
        hi += p * upper
    dmin, dmax = log_interval((1 + a*a) / w)
    assert norm == 1
    assert 100 * lo > 102 * dmax and 100 * hi < 103 * dmin
    print("Counterexample to the single-D endpoint bound: 1.02 < CMI/D < 1.03")


def check_weights():
    count = 0
    for n in range(3, 14):
        for j in range(n + 1):
            t = F(j, n)
            assert 4*t*(1-t) <= 1
            assert 1 + 12*min(t*t, (1-t)**2) <= 4
            for h in range(-3, 4):
                for k in range(-3, 4):
                    diff = ((1-t)*h*h+t*k*k-((1-t)*h+t*k)**2)
                    assert diff == t*(1-t)*(h-k)**2
                    count += 1
    print("Convex weight and temporal gradient controls:", count)


def check_recursions():
    count = 0
    for n in range(6, 30):
        for l in range(1, n - 1):
            if (n - l) % 2:
                continue
            r = (1 - F(l, n))**3
            aa = r*r/((1-r)*(2-r))
            for denom in (1, n**2):
                for numer in range(1, 9):
                    betaC = F(numer, denom)
                    direct = (r*r <= 16*betaC*(1-r)*(2-r)/(l*l))
                    scaled = (betaC/(n*n) >= aa*F(l*l, 16*n*n))
                    assert direct == scaled
                    count += 1
    print("Parity and cubic pressure comparisons:", count)


if __name__ == "__main__":
    check_binary()
    check_weights()
    check_recursions()
