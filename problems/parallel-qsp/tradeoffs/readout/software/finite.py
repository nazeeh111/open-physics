"""Exact finite bounds and a sign-only estimator for k=4, q=16.

The finite instance has absolute tolerance 1/100 and failure at most 1/20.
All decisions are rational, including the comparison with the unknown
algebraic row maxima. No grid is used as a substitute for an extremum.
Run this file with --negative COUNT to evaluate one sign histogram.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import ceil, comb, floor, isqrt, prod

Q = 16
K = 4
P = F(15, 16) ** 15 / 16
D = F(7, 8) ** 14 / 64
ETA = F(1, 100)
BUDGET_BIAS = F(1, 10000)
B = ((0, 0), (1, 1))
S = ((1, 0), (0, 1))


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def log_interval(n):
    """Enclose log n by range reduction and the atanh series."""

    def series(z):
        t = (z - 1) / (z + 1)
        require(0 <= t <= F(1, 3), "log series")
        count = 60
        a = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(count))
        return a, a + 2 * t ** (2 * count + 1) / ((2 * count + 1) * (1 - t * t))

    k = n.bit_length() - 1
    return tuple(k * a + b for a, b in zip(series(F(2)), series(F(n, 2**k)), strict=True))


def response(x):
    return (x**31 * (1 - x * x) / P) ** 4


def slot(row, x):
    a, b = row
    return x ** (2 * (Q - a - b) + 1) * (1 - x) ** (2 * a) * (1 + x) ** (2 * b)


def lower_norm(row):
    """Lower bound on M, exact for 00, 11, 10, 01."""
    a, b = row
    m = min(a, b)
    return D**m * m ** (2 * m) * 4 ** abs(a - b)


def envelope(row):
    """Integer coefficients of 2^33 times the binary marginal in z=(2x-1)^2."""
    a, b = row
    n = 2 * (Q - a - b) + 1
    vals = [0] * (2 * Q + 2)
    for i in range(n + 1):
        for j in range(2 * a + 1):
            for h in range(2 * b + 1):
                vals[i + j + h] += (
                    comb(n, i) * comb(2 * a, j) * (-1) ** j * comb(2 * b, h) * 3 ** (2 * b - h)
                )
    return [2 * t for t in vals[::2]]


def multiply(a, b):
    h = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            h[i + j] += u * v
    while len(h) > 1 and h[-1] == 0:
        h.pop()
    return h


def evaluate(coef, t):
    val = F(0)
    for c in reversed(coef):
        val = val * t + c
    return val


def certify_raw(pair):
    """Isolate the unique maximum and prove the integer ceiling."""
    A = (prod(lower_norm(row) for row in pair) / P**2) ** 2
    coef = multiply(*(envelope(row) for row in pair))
    scale = 2**66
    for x in [F(1, 2), F(3, 4), F(31, 32), F(1)]:
        marginal = prod(slot(row, x) + slot(row, 1 - x) for row in pair)
        require(evaluate(coef, (2 * x - 1) ** 2) == scale * marginal, "binary identity")
    der = [j * coef[j] for j in range(1, len(coef))]
    n = len(der) - 1
    # Coefficients of (1+t)^n derivative(t/(1+t)).
    terms = [sum(der[i] * comb(n - i, j - i) for i in range(j + 1)) for j in range(n + 1)]
    signs = [x > 0 for x in terms if x]
    require(signs[0] and not signs[-1] and signs == sorted(signs, reverse=True), "root")
    lo, hi = F(0), F(1)
    for _ in range(180):
        z = (lo + hi) / 2
        if evaluate(der, z) > 0:
            lo = z
        else:
            hi = z
    require(evaluate(der, lo) > 0 >= evaluate(der, hi), "critical bracket")
    a = evaluate(coef, lo) / scale
    b = sum(c * (hi if c > 0 else lo) ** i for i, c in enumerate(coef)) / scale
    require(0 < a <= b, "peak")
    V0, V1 = A * a * a / P**4, A * b * b / P**4
    l, u = log_interval(40)
    count = ceil(2 * V1 * u / ETA**2)
    require(count == ceil(2 * V0 * l / ETA**2), "raw rounding")
    return count


def lip_square():
    """Certify the global squared Lipschitz bound for g in sqrt(1-P)."""

    def log_slope(t):
        return 1 / (1 + t) + 120 / t - 7 / (1 - t) - 66 / (31 - 33 * t)

    zero = F(31, 33)
    upper = F(0)
    for a, b in [(F(0), zero), (zero, F(1))]:
        lo, hi = a, b
        for _ in range(40):
            t = (lo + hi) / 2
            if log_slope(t) > 0:
                lo = t
            else:
                hi = t
        require(a < lo < hi < b and log_slope(lo) > 0 >= log_slope(hi), "lip root")
        u = (
            4
            * (1 + hi)
            * hi**120
            * (1 - lo) ** 7
            * max((31 - 33 * lo) ** 2, (31 - 33 * hi) ** 2)
            / P**8
        )
        upper = max(upper, u)
    require(upper <= 50, "global Lipschitz inequality")
    return upper


def bias():
    """Cover the largest eigenvalue by 256 closed cells and a small-spectrum case."""
    # If x<=1/2 then P<=1/8 and P^(1/4)<=3/4.
    upper = max(2 * response(F(1, 2)), response(F(3, 4)))
    for i in range(256, 512):
        lo, hi = F(i, 512), F(i + 1, 512)
        y = 1 - lo
        shift = y**4 / (4 * lo**3)
        xupper = min(F(1), hi + shift)
        slope = (
            4
            * xupper**123
            * (1 - lo * lo) ** 3
            * max(abs(31 - 33 * t * t) for t in (lo, xupper))
            / P**4
        )
        upper = max(upper, shift * slope + response(y))
    require(upper <= BUDGET_BIAS, "bias bound")
    return upper


def certify_sign():
    lip_square()
    bias()
    # The first comparison excludes a large deviation in square root space.
    coarse = F(3, 2000)
    threshold = F(1, 1000)
    # Both square roots separated by at most coarse, one probability <= threshold.
    # sqrt(1/1000)<1/31, so both probabilities are below 1/500.
    require(
        F(1, 31) ** 2 > threshold and (F(1, 31) + coarse) ** 2 < F(1, 500),
        "small binomial mean",
    )
    require(
        F(249, 250) ** 2 > F(31, 33) and response(F(249, 250)) < ETA - BUDGET_BIAS,
        "near-pure approximation",
    )
    # Otherwise sqrt(min/max)>0.95 and KL >= 1.9 times squared root separation.
    require(1 - 32 * coarse > F(95, 100) and F(1, 32) ** 2 < threshold, "relative gap")
    require(F(195, 100) ** 2 / 2 > F(19, 10), "binomial curvature")
    # Even either endpoint of the displayed 12-decimal interval
    # may be reported without increasing the trial budget.
    rounding = F(1, 10**11)
    require(4 * F(1, 2**128) / P**4 + F(2, 10**12) < rounding, "display allowance")
    rho = F(19, 10) * ((ETA - BUDGET_BIAS - rounding) / 10) ** 2
    require(coarse**2 > rho, "large binomial gap")
    l, u = log_interval(40)
    count = ceil(u / rho)
    require(count == ceil(l / rho), "sign rounding")
    return count


def tables():
    options = [(a, b) for a in range(3) for b in range(3)]
    for t in combinations_with_replacement(options, 4):
        if all(sum(col) == 2 for col in zip(*t, strict=True)):
            yield t


def enlarged(table, x, mode):
    """For two selected states replace row norms by rational lower bounds.

    Only the final probability vector is needed. It must be positive.
    Passing each enlarged success on with one common probability,
    otherwise recording failure, gives the true law on these two states.
    """
    y = 1 - x
    A = prod(lower_norm(row) for row in table) / P**4
    s = prod((slot(row, x) + slot(row, y)) / lower_norm(row) for row in table)
    signal = (response(x) + response(y)) / A
    mean = x**4 + y**4
    plus, minus = (s + signal) / 2, (s - signal) / 2
    sign_marginal = ((1 + mean) / 2, (1 - mean) / 2)
    if mode == "erased":
        result = [plus, minus, 1 - s]
    elif mode == "full":
        result = [plus, minus, sign_marginal[0] - plus, sign_marginal[1] - minus]
    elif mode == "sign":
        result = list(sign_marginal)
    else:
        raise ValueError(mode)
    require(min(result) > 0 and sum(result) == 1, "enhanced law")
    return result


def lower(mode, forced, xy):
    x, y = (F(i, 10**7) for i in xy)
    target = lambda t: response(t) + response(1 - t)
    require(abs(target(x) - target(y)) > 2 * ETA, "state separation")
    upper = F(0)
    checked = 0
    for table in tables():
        if forced and not all(a + b == 1 for a, b in table):
            continue
        first = enlarged(table, x, mode)
        second = enlarged(table, y, mode)
        bound = sum((a - b) ** 2 / (2 * min(a, b)) for a, b in zip(first, second, strict=True))
        checked += 1
        upper = max(upper, bound)
    require(checked == (1 if forced else 9), "all tables")
    l, _ = log_interval(19)
    return floor(F(9, 10) * l / upper)


def sign_estimate(count, negative, bits=128):
    """Outward interval for g of the empirical, clipped sign mean."""
    if type(negative) is not int or not 0 <= negative <= count:
        raise ValueError("negative count outside the experiment")
    z = max(F(0), 1 - F(2 * negative, count))
    scale = 2**bits
    root = isqrt(z.numerator * scale**2 // z.denominator)
    lo = F(root, scale)
    hi = min(F(1), F(root + 1, scale))
    require(lo * lo <= z <= hi * hi, "square-root enclosure")
    a = z**31 * (1 - hi) ** 4 / P**4
    b = z**31 * (1 - lo) ** 4 / P**4
    require(0 <= a <= b <= 1, "estimate")
    return a, b


def outward(interval, places=12):
    scale = 10**places

    def fmt(n):
        return f"{n // scale}.{n % scale:0{places}d}"

    a, b = interval
    return f"[{fmt(floor(a * scale))}, {fmt(ceil(b * scale))}]"


def report():
    sign = certify_sign()
    forced, paired = certify_raw(S), certify_raw(B)
    print("k=4 cap=16 tolerance=1/100 failure=1/20")
    print("Observation   Tables   expected lower   fixed upper")
    for mode, restricted, xy, n in [
        ("erased", True, (9707000, 9726742), forced),
        ("erased", False, (9707000, 9726742), paired),
        ("full", True, (9824000, 9827890), sign),
        ("full", False, (9560000, 9567553), paired),
        ("sign", False, (9824000, 9827890), sign),
    ]:
        low = lower(mode, restricted, xy)
        require(0 < low <= n, "count order")
        print(f"{mode:11s} {'forced' if restricted else 'all':8s} {low:15d} {n:15d}")
    require(sign_estimate(sign, sign) == (0, 0), "all negative")
    require(sign_estimate(sign, 0) == (0, 0), "all positive")
    try:
        sign_estimate(sign, sign + 1)
    except ValueError:
        pass
    else:
        raise ArithmeticError("rejected count")
    print("Hypothetical 118,000 negatives", outward(sign_estimate(sign, 118000)))
    return sign


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument(
        "--negative", type=int, help="number of negative signs in the certified batch"
    )
    ns = cli.parse_args()
    n = report()
    if ns.negative is not None:
        try:
            print("Histogram result", outward(sign_estimate(n, ns.negative)))
        except ValueError as exc:
            cli.error(str(exc))
