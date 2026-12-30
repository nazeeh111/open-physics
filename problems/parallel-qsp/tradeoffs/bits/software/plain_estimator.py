"""Estimate the separated beta filter from a joint-success count alone.

Each of N fixed independent trials returns one bit. The large-q estimator
works for fixed even k. The interval and safe budget hold for all q >= 2.
Supply exact rationals as integers, fractions or quoted decimals.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil, isqrt


def rational(value):
    if type(value) not in (int, str, Q):
        raise ValueError("use integers or quoted rational values")
    try:
        return Q(value)
    except (ZeroDivisionError, ValueError) as exc:
        raise ValueError("invalid rational input") from exc


def check_rank(d):
    if d is not None and (type(d) is not int or d < 2):
        raise ValueError("rank must be an integer >= 2 or unspecified")


def check_powers(k, n):
    if type(k) is not int or k < 2 or k % 2:
        raise ValueError("k must be even and at least two")
    if type(n) is not int or n < 3 or not n % 2:
        raise ValueError("n must equal 2q-1 with q an integer at least two")


def inputs(k, q, eta, delta):
    if type(k) is not int or k < 2 or k % 2:
        raise ValueError("k must be even and at least two")
    if type(q) is not int or q < 2:
        raise ValueError("q must be an integer at least two")
    eta = rational(eta)
    delta = rational(delta)
    if not 0 < eta <= Q(1, 48):
        raise ValueError("eta must lie in (0,1/48]")
    if not 0 < delta <= Q(1, 16):
        raise ValueError("delta must lie in (0,1/16]")
    a = (ceil(2 / delta) - 1).bit_length()
    p = Q(q - 1, q) ** (q - 1) / q
    A = (4 / p) ** k
    H = Q(k - 1, k) ** (k - 1) / k
    n = 2 * q - 1
    return n, a, A, H ** (n - 1), eta


def safe_rounds(k, q, eta, delta):
    """Finite sufficient N, or None if this particular bound is inconclusive."""
    _, a, A, excess, eta = inputs(k, q, eta, delta)
    g = 2 * eta - A * excess
    if g <= 0:
        return None
    max_s = min(1, 1 / A + excess)
    return ceil(a * max(64 * max_s * (A / g) ** 2, 10 * A / g))


def split(k, n, l, s):
    """Joint success and normalized target at masses (1-s,s/l,...,s/l)."""
    check_powers(k, n)
    if type(l) is not int or l < 1:
        raise ValueError("tail length must be a positive integer")
    s = rational(s)
    if not 0 <= s <= 1:
        raise ValueError("tail mass must lie in [0,1]")
    x, y = 1 - s, s / l

    def slot(z, sign):
        return z**n * (1 + sign * z) ** 2 / 4

    xp, xm = slot(x, 1), slot(x, -1)
    yp, ym = slot(y, 1), slot(y, -1)
    m = k // 2
    return ((xp + l * yp) * (xm + l * ym)) ** m, (xp * xm) ** m + l * (yp * ym) ** m


def upper(k, n, d, v, a, N):
    """One-sided estimate of F(v) at sufficiently large q. Return B and split mass."""
    check_powers(k, n)
    check_rank(d)
    if type(a) is not int or a < 5 or type(N) is not int or N <= 0:
        raise ValueError("integer a >= 5 and N >= 1 required")
    v = rational(v)
    if not 0 <= v <= 1:
        raise ValueError("success endpoint must lie in [0,1]")
    if v == 0:
        return Q(0), None if d is None else Q(0)
    if d is None or v > Q(1, 2 ** ((n + 2) // 3)):
        return v, None
    lo, hi = Q(0), Q(1, n * n)
    l = d - 1
    if split(k, n, l, hi)[0] < v:
        # The asymptotic cutoff need not be valid at small degrees.
        return v, None
    while True:
        mid = (lo + hi) / 2
        s, target = split(k, n, l, mid)
        if v - Q(a, 4 * N) <= s <= v:
            return Q(ceil(N * target + Q(a, 2)), N), mid
        if s < v:
            lo = mid
        else:
            hi = mid


@dataclass(frozen=True)
class Estimate:
    value: Q
    interval: tuple[Q, Q]
    narrow: bool
    branch: str


def estimate(k, q, J, N, eta, delta, d=None):
    """Rank <= d, or all finite ranks when d is None. No observed sign.

    The interval has unconditional coverage >= 1-delta, at every degree.
    The non-midpoint estimates require the asymptotic assumptions and
    budget in the separated-table theorem. A narrow interval allows its midpoint.
    """
    n, a, A, excess, eta = inputs(k, q, eta, delta)
    if type(N) is not int or N <= 0 or type(J) is not int or not 0 <= J <= N:
        raise ValueError("require integer counts, N > 0 and 0 <= J <= N")
    check_rank(d)
    j = isqrt(J * a)
    ceiling = j + int(j * j != J * a)
    u = Q(0 if J <= a else max(0, J + a - 2 * ceiling), N)
    v = min(Q(1), Q(J + a + 2 * ceiling, N))
    left, right = max(Q(0), A * (u - excess)), min(Q(1), A * v)
    if left > right:
        left, right = Q(0), Q(1)
    if right - left <= 2 * eta:
        return Estimate((left + right) / 2, (left, right), True, "midpoint")
    b, mass = upper(k, n, d, v, a, N)
    result = min(Q(1), max(Q(0), A * b - eta))
    branch = "equal split" if mass is not None else "frequency"
    return Estimate(result, (left, right), False, branch)


def bounds(low, high, digits=12):
    """Directed decimal display. Internal checks always use exact values."""
    base = 10**digits

    def fmt(x):
        return f"{x // base}.{x % base:0{digits}d}"

    return f"[{fmt((low * base) // 1)}, {fmt(ceil(high * base))}]"


def show(number):
    try:
        return str(number)
    except ValueError:
        return f"{hex(number.numerator)}/{hex(number.denominator)}"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("q", type=int)
    parser.add_argument("eta")
    parser.add_argument("delta")
    parser.add_argument("--rank", type=int)
    parser.add_argument("--counts", nargs=2, type=int, metavar=("SUCCESS", "TRIALS"))
    parser.add_argument("--exact", action="store_true", help="also show exact fractions")
    args = parser.parse_args()
    try:
        check_rank(args.rank)
        sufficient = safe_rounds(args.k, args.q, args.eta, args.delta)
        print(
            "Finite sufficient budget",
            "inconclusive" if sufficient is None else show(sufficient),
        )
        if args.counts is not None:
            ans = estimate(args.k, args.q, *args.counts, args.eta, args.delta, args.rank)
            print("Estimate bracket", bounds(ans.value, ans.value))
            print("Confidence interval", bounds(*ans.interval))
            if args.exact:
                print("Exact estimate", show(ans.value))
                print("Exact endpoints", *(show(value) for value in ans.interval))
            print("Rule", ans.branch)
            print("Exact width at most twice the requested error", ans.narrow)
            if not ans.narrow:
                print("This interval alone does not certify the requested error.")
                print(
                    "The estimate uses a large-degree theorem with a separate budget assumption."
                )
    except ValueError as error:
        parser.error(str(error))
