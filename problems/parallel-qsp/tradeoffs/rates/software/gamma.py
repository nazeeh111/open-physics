"""Integer certificate for the quadratic-factor bounds.

Run with Python 3.12 using python3 -BSO gamma.py.
All interval endpoints are integers in units of 1/Q. The linear-factor
comparison uses exact fractions. No floating-point evaluation is used.
"""

from fractions import Fraction
from math import isqrt

N = 1 << 14
Q = 10**18
M = 6 * Q // 25
LAMBDA = 191 * Q // 200


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def ceildiv(a, b):
    return -((-a) // b)


def cosine_nodes(n):
    """Enclose cos((2j+1) pi/(2n)), in the order given by angle bisection."""
    if n == 1:
        yield 0, 0
        return
    require(n > 1 and n % 2 == 0, "expected a power of two")
    for a, b in cosine_nodes(n // 2):
        lo = isqrt(Q * (Q + a) // 2)
        hi = min(Q, isqrt(Q * (Q + b) // 2) + 1)
        yield lo, hi
        yield -hi, -lo


def log_bounds(x):
    """Enclose Q log(x/Q) by flooring the first 16 terms separately."""
    p, q = x - Q, x + Q
    require(x > 0 and 4 * abs(p) <= q, "log argument outside certificate")
    numerator, denominator = 2 * Q * p, q
    p2, q2 = p * p, q * q
    total = 0
    for j in range(1, 32, 2):
        total += numerator // (j * denominator)
        numerator *= p2
        denominator *= q2
    # At most one unit of absolute tail error and 16 units of flooring.
    return total - 1, total + 17


def price_floor(x):
    """Floor of Q d(x/Q), using the linear pieces of the price table."""
    if x >= 0:
        return min(Q + x, max(x, 2 * (Q - x)))
    return max(Q + x, min((Q - x) // 2, max(-x, 2 * (Q + x))))


def deficit_bounds(lo, hi):
    """Enclose the deficit D given lower and upper bounds on sin^2(t/2)."""
    lo, hi = max(0, lo), min(Q, hi)
    require(lo <= hi, "empty squared-sine interval")

    def remaining(z):
        if Q * z <= M * M:
            return 0
        # Floor of Q sqrt(1 - (M/Q)^2 / (z/Q)).
        return isqrt((Q * Q * z - Q * M * M) // z)

    return max(0, Q - remaining(hi) - 1), Q - remaining(lo)


def integrand_lower(a, b):
    """Enclose R(t) and bound Q R(t) log d(cos(t)) from below."""
    require(-Q <= a <= b <= Q, "invalid cosine interval")
    # Bounds on Q sqrt(8 (1 - cos^2(t))).
    u = isqrt(8 * (Q * Q - max(a * a, b * b)))
    sq_min = 0 if a <= 0 <= b else min(a * a, b * b)
    v = isqrt(8 * (Q * Q - sq_min)) + 1
    left = deficit_bounds((3 * Q - b - v) // 6, ceildiv(3 * Q - a - u, 6))
    right = deficit_bounds((3 * Q - b + u) // 6, ceildiv(3 * Q - a + v, 6))
    lo = Q - ceildiv(LAMBDA * (left[1] + right[1]), Q)
    hi = Q - LAMBDA * (left[0] + right[0]) // Q
    require(0 <= lo <= hi <= Q, "invalid density interval")
    # The price is 2-Lipschitz. Its logarithm can have either sign.
    f_lo, _ = log_bounds(price_floor(a) - 2 * (b - a))
    return min(lo * f_lo, hi * f_lo) // Q


def check_integral():
    require(Q % 4000 == 0, "scale must represent the rational constants")
    # 2 Q / (33 * 4^33 * (1 - 1/16)) < 1.
    require(32 * Q < 33 * 15 * 4**33, "log series tail too large")
    count = 0
    total = 0
    for a, b in cosine_nodes(N):
        count += 1
        total += integrand_lower(a, b)
    require(count == N, "incorrect number of midpoint cosines")
    delta = ceildiv((Q - M) * log_bounds(Q - M)[1] + (Q + M) * log_bounds(Q + M)[1], Q)
    # Twice the normalized integral costs at most 5/N in quadrature error.
    margin = (2 * total - 5 * Q) // N
    margin += 4 * LAMBDA * M * log_bounds(4 * Q // 3)[0] // (Q * Q)
    margin -= ceildiv(4 * LAMBDA * delta, Q) + log_bounds(353 * Q // 400)[1]
    require(margin > Q // 4000, "insufficient lower bound for the log margin")
    print("panels =", count)
    print("scale =", Q)
    print("scaled midpoint sum lower bound =", total)
    print("scaled Delta_m upper bound =", delta)
    print("scaled log margin lower bound =", margin)
    print("scaled threshold =", Q // 4000)


def check_linear_comparison():
    # Machin's identity and alternating series, with the last index included.
    def atan_sum(q, last):
        return sum(
            Fraction((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(last + 1)
        )

    pi_lo = 16 * atan_sum(5, 7) - 4 * atan_sum(239, 2)
    catalan_hi = sum(Fraction((-1) ** j, (2 * j + 1) ** 2) for j in range(201))
    t = Fraction(221, 421)
    log_lo = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(20))
    require(0 < 4 * catalan_hi < pi_lo * log_lo, "linear base comparison failed")
    require(
        353**90 > 13 * (4 * 90 + 1) * 321**90,
        "power comparison at k = 90 failed",
    )
    print("linear base < 321/100")
    print("power comparison at k = 90 passed")


if __name__ == "__main__":
    check_integral()
    check_linear_comparison()
