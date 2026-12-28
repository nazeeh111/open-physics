"""Exact rational checks for the five-site rank theorem.

Run with Python 3.12 or newer using python3 -BSO rank.py.
Only the standard library is needed.
"""

from fractions import Fraction as F


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def short_log(x):
    """Enclose log(x) on [1, 2] by the atanh series and a geometric tail."""
    z = (x - 1) / (x + 1)
    require(0 <= z <= F(1, 3), "invalid logarithm reduction")
    lo = 2 * sum(z**i / i for i in range(1, 20, 2))
    return lo, lo + 2 * z**21 / (21 * (1 - z * z))


TWO_LO, TWO_HI = short_log(F(2))


def log_bounds(x):
    require(isinstance(x, F) and x >= 1, "expected a rational at least one")
    n = 0
    while x > 2:
        x /= 2
        n += 1
    lo, hi = short_log(x)
    return lo + n * TWO_LO, hi + n * TWO_HI


def psi(r):
    require(0 <= r <= 1, "reciprocal outside [0, 1]")
    return r * (2 + r * r) / 3


def check_constants():
    rho = F(1411, 2500)
    lo, hi = log_bounds((1 + rho) / (1 - rho))
    require(rho + (1 - rho * rho) * lo / 2 > 1, "m(rho) lower bound")
    require(hi < F(32, 25), "twice atanh(rho) upper bound")
    scale = F(113, 200)
    require(rho < scale and (1 + scale) / (1 - scale) < F(18, 5), "displacement constants")


def R(l):
    """Two exact updates from the initial bound on v/h or p/h."""
    y = F(18, 5) * l
    for _ in range(2):
        r = (y + l) / (y + 2 - l)
        s = F(113, 200) * psi(r)
        y = l * (1 + s) / (1 - s)
    return y


def check_strip(j):
    """Check j/10 <= lambda <= (j+1)/10, including both t tails."""
    a = 1 / R(F(j + 1, 10))
    b = 1 / R(F(10 - j, 10))
    c = 1 / (1 + a)
    K = 1 + b + b / a
    e = max(c, b / (2 * a))
    beta_lo = log_bounds(1 + b)[0]
    require(K * c >= e and e >= c, f"monotonicity in strip {j}")

    def denominator_hi(t):
        return log_bounds(K + e * t)[1]

    t0 = F(1, 4)
    small = a * c / (1 + t0) + beta_lo / ((1 + a + t0) * denominator_hi(t0))
    require(small > F(32, 75), f"small t in strip {j}")
    for i in range(16):
        t = t0 * F(3, 2) ** i
        upper = t * F(3, 2)
        r = upper / (upper + 2) if i < 15 else F(1)
        left = log_bounds((1 + t) / (1 + c * t))[0]
        left += log_bounds(1 + c * t)[0] * beta_lo / denominator_hi(t)
        right = F(32, 25) * psi(r)
        require(left - right > F(1, 100), f"strip {j}, interval {i}")


def main():
    check_constants()
    print("Displacement constants verified.")
    for j in range(10):
        check_strip(j)
    print("Verified 10 small-t bounds after division by t.")
    print("Verified 150 bounded intervals and 10 infinite tails with margin > 1/100.")


if __name__ == "__main__":
    main()
