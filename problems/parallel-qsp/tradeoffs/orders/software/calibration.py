"""Exact checks for a calibrated marker interval and a failing smaller scale.

The equation for w is (2w-1) exp(2w)=2w+1. At the solution,
alpha/2 = w - 1/(4w) and v = 1/(1 - 1/(4w^2)).
All accepted comparisons here use rational endpoints.
"""
from fractions import Fraction as Q


def require(condition):
    if not condition:
        raise ArithmeticError("Rational separation failed")


def sign(w):
    x = 2 * w
    total = term = Q(1)
    for j in range(1, 48):
        term *= x / j
        total += term
    # The next term and every subsequent term ratio are at most x/48.
    tail = term * x / (48 - x)
    if (x - 1) * total > x + 1:
        return 1
    require((x - 1) * (total + tail) < x + 1)
    return -1


def half_alpha():
    lo, hi = Q(1, 2), Q(1)
    require(sign(lo) < 0 < sign(hi))
    for _ in range(52):
        w = (lo + hi) / 2
        if sign(w) < 0:
            lo = w
        else:
            hi = w
    a, b = (x - 1 / (4 * x) for x in (lo, hi))
    require(1 / (1 - 1 / (4 * lo * lo)) < 2)
    require(Q(2, 5) < a < b < Q(1, 2))
    scale = 10**12
    k = int(a * scale)
    require(k < a * scale < b * scale < k + 1)
    print("alpha/2 in units of 10^-12", k, k + 1)
    return a, b


def check(s, lo, hi):
    j = s * s
    d, q = j * j, 1 << j
    # log(2) = 2 atanh(1/3). Bound the remaining series by a geometric sum.
    l2 = 2 * sum(Q(1, (2 * i + 1) * 3**(2 * i + 1)) for i in range(20))
    u2 = l2 + Q(9, 4 * 41 * 3**41)
    require(Q(1, 4) < l2 < u2 < 1)
    m = int(d / (2 + j * l2))
    require(m == int(d / (2 + j * u2)) and 1 <= 2 * m <= d)
    n = d * q
    N = n - m
    S = Q(N, m)
    cmin, cmax = lo + Q(1, s), hi + Q(2, s)
    require(cmax < 1 and S > 2)
    # log A < log(10S) < bit_length(N)+4. Thus lambda exceeds lam.
    lam = 2 - (N.bit_length() + 4) / S
    require(lam > 1)
    margin = lam * cmin * (1 - q / S) - 2 * hi
    require(margin > 0)
    # kappa > 1/2, B^s' <= sqrt(A), A <= 10S and delta <= delta_bound.
    delta_bound = max(1 / S, Q(1, 2 * q))
    require(10 * S * delta_bound**2 < Q(1, 4))
    # Take c0 = alpha/2 - .01. At v* in (1,2) use log(1-z) >= -z/(1-z).
    # Normalize by m*v* and allow 1/m for the log(2) loss in log cosh.
    c0 = hi - Q(1, 100)
    failure = 2 * lo - 2 * c0 / (1 - 4 * c0 / S) - Q(1, m)
    require(failure > 0)
    print(j, m, int(margin * 10**6), int(failure * 10**6))


if __name__ == "__main__":
    a, b = half_alpha()
    print("log2(q) markers lower_growth_margin lower_failure_margin (millionths)")
    for s in (8, 12, 32, 64, 128):
        check(s, a, b)
