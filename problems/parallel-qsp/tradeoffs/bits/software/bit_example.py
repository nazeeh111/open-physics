"""Exact check of joint-success-only estimation at k=4, q=16.

Use Python 3.12 with the standard library. The mathematical ingredients are
the merging proposition and the raw second moment bound for separated slots.
No sampling or floating point operation is used.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from heapq import heappop, heappush
from math import ceil, comb, factorial

K, QD = 4, 16
M = K // 2
N = 2 * QD - 1
D = K * (N + 2)
A = (4 * QD / Q(QD - 1, QD) ** (QD - 1)) ** K
ERROR = Q(1, 100)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def convolve(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def power(a, e):
    result = [1]
    for _ in range(e):
        result = convolve(result, a)
    return result


def add(a, b):
    return [x + y for x, y in zip(a, b, strict=True)]


def slot(a, b, d, sign):
    # For x varying from a/d to b/d, the coefficient of u^(n+2-i) v^i
    # in (d*x)^n (d+sign*d*x)^2. Here u+v=1.
    return convolve(power([a, b], N), power([d + sign * a, d + sign * b], 2))


def bernstein(a, b, d, mixed):
    xp, xm = [slot(a, b, d, s) for s in (1, -1)]
    yp, ym = [slot(d - a, d - b, d, s) for s in (1, -1)]
    poly = power(convolve(add(xp, yp), add(xm, ym)), M)
    if mixed:
        xonly = power(convolve(xp, xm), M)
        yonly = power(convolve(yp, ym), M)
        poly = [p - x - y for p, x, y in zip(poly, xonly, yonly, strict=True)]
    require(all(x >= 0 for x in poly), "negative homogeneous coefficient")
    # Store all Bernstein controls over one denominator.
    scale = factorial(D)
    den = scale * d**D * 4**K
    c = [p * (scale // comb(D, i)) for i, p in enumerate(poly)]
    return c, den


def halve(c):
    # Both child denominators acquire a factor of 2^D.
    left, right = [], []
    for j in range(D + 1):
        left.append(c[0] << (D - j))
        right.append(c[-1] << (D - j))
        c = [c[i] + c[i + 1] for i in range(D - j)]
    return left, right[::-1]


def direct(x, mixed):
    # Independent polynomial evaluation from the normalized local effects.
    y = 1 - x

    def term(z, sign):
        return z * (z ** (QD - 1) * (1 + sign * z) / 2) ** 2

    def signal(z):
        return (z**N * (1 - z**2) / 4) ** K

    value = ((term(x, 1) + term(y, 1)) * (term(x, -1) + term(y, -1))) ** M
    return value - (signal(x) + signal(y) if mixed else 0)


def bound(a, b, d, mixed, digits=24):
    # Priority queue over a partition, largest remaining upper control first.
    c, den = bernstein(a, b, d, mixed)
    low = Q(c[0], den)
    best = Q(a, d)
    scale = 10**digits
    steps = 0
    cells = []

    def push(row, divisor, start, end):
        nonlocal low, best
        for i, point in [(0, start), (-1, end)]:
            if row[i] * low.denominator > low.numerator * divisor:
                best = point
                low = Q(row[i], divisor)
        heappush(cells, (-Q(max(row), divisor), start, end, row, divisor))

    push(c, den, Q(a, d), Q(b, d))
    while -cells[0][0] * scale > low * (scale + 1):
        _, start, end, row, divisor = heappop(cells)
        middle = (start + end) / 2
        left, right = halve(row)
        push(left, divisor << D, start, middle)
        push(right, divisor << D, middle, end)
        steps += 1
        require(steps <= 1024, "subdivision budget exceeded")
    require(direct(best, mixed) == low, "sample discrepancy")
    return low, -cells[0][0], steps


def log40():
    def series(z):
        # log((1+z)/(1-z)) from the geometric series of its derivative.
        count = 24
        lower = sum(2 * z ** (2 * j + 1) / (2 * j + 1) for j in range(count))
        tail = 2 * z ** (2 * count + 1) / ((2 * count + 1) * (1 - z * z))
        return lower, lower + tail

    two = series(Q(1, 3))
    quarter = series(Q(1, 9))
    return [5 * i + j for i, j in zip(two, quarter, strict=True)]


def decimal_bounds(low, high, digits):
    den = 10**digits
    a = (den * low) // 1
    b = ceil(high * den)
    return f"[{a}, {b}] / 10^{digits}"


def centered(successes, rounds, vmax, bias):
    """A rational estimate from a count at the certified budget."""
    if type(successes) is not int or not 0 <= successes <= rounds:
        raise ValueError("integer success count outside the budget")
    t = (ERROR - bias) / vmax
    return 6 * A * successes / (rounds * (6 + (t * A) ** 2)) - bias


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--successes", type=int, help="count at the exact budget printed here")
    args = parser.parse_args()
    mixed_low, mixed_high, count = bound(1, 2, 2, True, 40)
    tail_low, tail_high, _ = bound(4, 5, 5, True, 3)
    require(tail_low <= tail_high < mixed_low, "cannot exclude x >= 4/5")
    max_h = Q(N, N + 2) ** (M * N) / (2 * (N + 2)) ** K
    require(Q(4, 5) ** (K * (N - 1)) < max_h, "cannot match success")
    b_low, b_high = A * mixed_low / 2, A * mixed_high / 2
    print("Maximal mixed term M", decimal_bounds(mixed_low, mixed_high, 72), count, "splits")
    print("For x >= 4/5 the upper bound is below the global lower bound")
    print("Unbounded-rank ambiguity b", decimal_bounds(b_low, b_high, 64))
    raw_low, raw_high, count = bound(1, 2, 2, False)
    V_low, V_high = A**2 * raw_low, A**2 * raw_high
    print("Worst raw moment", decimal_bounds(V_low, V_high, 15), count, "splits")
    lo, hi = log40()
    # The unsigned statistic subtracts b_high after the raw transform.
    # Its residual bias is at most b_high. Choose the same certified V_high.
    require(b_high < ERROR, "bias budget exhausted")
    least = ceil(2 * V_low * lo / ERROR**2)
    most = ceil(2 * V_high * hi / (ERROR - b_high) ** 2)
    require(least == most, "round ceilings not isolated")
    print("Sufficient signed and unsigned rounds", least)
    print("State copies", K * least)
    step = centered(1, least, V_high, b_high) - centered(0, least, V_high, b_high)
    require(step > 0 and step <= A / least, "payoff scale")
    require(centered(0, least, V_high, b_high) == -b_high, "constant shift")
    require(centered(least, least, V_high, b_high) == step * least - b_high, "linearity")
    if args.successes is not None:
        try:
            value = centered(args.successes, least, V_high, b_high)
        except ValueError as error:
            parser.error(str(error))
        print("Centered estimate bracket", decimal_bounds(value, value, 18))


if __name__ == "__main__":
    main()
