"""Verify rational certificates for Phi_m(t), independently of how they were found."""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, pairwise
from math import ceil, floor
from pathlib import Path
from typing import NamedTuple

ETA = Q(1, 10**24)  # Entrywise error budget for the matrix of logarithms.
TOL = Q(1, 10**12)
PLACES = 15


def require(condition, message):
    if not condition:
        raise ValueError(message)


def outward(lo, hi, digits):
    scale = 10**digits
    return Q(floor(scale * lo), scale), Q(ceil(scale * hi), scale)


def decimal(x, digits=PLACES):
    """Format only exact multiples of the requested decimal unit."""
    scale = 10**digits
    units = abs(x) * scale
    require(units.denominator == 1, "unrounded decimal")
    whole, part = divmod(units.numerator, scale)
    return ("-" if x < 0 else "") + f"{whole}.{part:0{digits}d}"


def atan_bounds(d):
    # Even number of terms. The next term is positive.
    n = 32
    lo = sum(Q((-1) ** i, (2 * i + 1) * d ** (2 * i + 1)) for i in range(n))
    return lo, lo + Q(1, (2 * n + 1) * d ** (2 * n + 1))


@cache
def pi_bounds():
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    return outward(16 * a - 4 * d, 16 * b - 4 * c, 36)


def sin_bounds(frac):
    """sin(frac*pi) for 0 < frac <= 1/2."""
    require(0 < frac <= Q(1, 2), "sine argument")
    lo, hi = pi_bounds()
    x, y = frac * lo, frac * hi
    term = x
    s = Q(0)
    for k in range(1, 44, 2):
        s += term
        term = -term * x * x / ((k + 1) * (k + 2))
    # Degree 44 with zero even coefficients, and sine is 1-Lipschitz.
    err = abs(term) + (y - x)
    return outward(s - err, s + err, 34)


def reduced_log(x):
    require(1 <= x <= 2, "log argument outside [1,2]")
    z = (x - 1) / (x + 1)
    power = z
    lo = Q(0)
    for k in range(1, 72, 2):
        lo += 2 * power / k
        power *= z * z
    # Bound the positive tail by replacing all its denominators by 73.
    return outward(lo, lo + 2 * power / (73 * (1 - z * z)), 32)


@cache
def log_two():
    return reduced_log(Q(2))


def log_sine(frac):
    x, y = sin_bounds(frac)
    require(0 < x <= y and x <= 1, "sine not isolated from zero")
    change = (y - x) / x  # log(y) - log(x) <= (y-x)/x.
    shift = 0
    while x < 1:
        x *= 2
        shift += 1
    a, b = reduced_log(x)
    c, d = log_two()
    return outward(a - shift * d, b - shift * c + change, 32)


@cache
def matrix(m):
    """Rows are extrema j=0,...,m. Columns are roots i=1,...,m."""
    require(type(m) is int and m >= 1, "positive integer m required")
    logs = {k: log_sine(Q(k, 4 * m)) for k in range(1, 2 * m, 2)}
    c, d = log_two()

    def entry(j, i):
        # |cos A - cos B| = 2 sin((A+B)/2) |sin((A-B)/2)|.
        k = 2 * j + 2 * i - 1
        u, v = logs[min(k, 4 * m - k)]
        a, b = logs[abs(2 * j - 2 * i + 1)]
        lo, hi = c + u + a, d + v + b
        mid = round((lo + hi) / (2 * ETA)) * ETA
        require(mid - ETA <= lo <= hi <= mid + ETA, "insufficient log precision")
        return mid

    return tuple(tuple(entry(j, i) for i in range(1, m + 1)) for j in range(m + 1))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def norm1(x):
    return sum(map(abs, x))


def osc(x):
    return max(x) - min(x)


def parse(line):
    def unique(items):
        data = dict(items)
        require(len(data) == len(items), "duplicate key")
        return data

    return json.loads(line, object_pairs_hook=unique)


def number(s):
    require(type(s) is str, "rational string required")
    try:
        x = Q(s)
    except (ValueError, ZeroDivisionError):
        raise ValueError("invalid fraction") from None
    require(str(x) == s, "noncanonical fraction")
    return x


class Point(NamedTuple):
    t: Q
    lower: Q
    upper: Q
    intercept: Q
    penalty: Q


def verify(m, t, data):
    """Check one witness against a separately specified m and rational t."""
    require(type(m) is int and m >= 1 and type(t) is Q and t >= 0, "bad inputs")
    keys = {"m", "t", "alpha", "p", "n"}
    require(type(data) is dict and set(data) == keys, "wrong certificate fields")
    require(type(data["m"]) is int and data["m"] == m, "wrong m")
    require(number(data["t"]) == t, "wrong budget")

    def vector(key, size):
        v = data[key]
        require(type(v) is list and len(v) == size, "wrong length for " + key)
        return tuple(map(number, v))

    alpha, p, n = vector("alpha", m), vector("p", m + 1), vector("n", m + 1)
    require(sum(alpha) == 0, "nonzero sum")
    require(norm1(alpha) <= t, "budget exceeded")
    for prob in (p, n):
        require(min(prob) >= 0 and sum(prob) == 1, "invalid probability vector")

    f = matrix(m)
    y = [int(j == 0) + dot(row, alpha) for j, row in enumerate(f)]
    upper = osc(y) + 2 * ETA * norm1(alpha)
    q = tuple(a - b for a, b in zip(p, n, strict=True))
    g = [dot(q, col) for col in zip(*f)]
    penalty = osc(g) / 2 + ETA * norm1(q)
    # The independent floor 1/m uses the exact alternating annihilator.
    lower = max(Q(1, m), q[0] - t * penalty)
    require(lower <= upper, "inconsistent bounds")
    lo, hi = outward(lower, upper, PLACES)
    require(hi - lo < TOL, "certificate too wide")
    return Point(t, lo, hi, q[0], penalty)


def read(m, path):
    points = []
    for line in path.read_text(encoding="ascii").splitlines():
        data = parse(line)
        require(type(data) is dict and "t" in data, "missing budget")
        point = verify(m, number(data["t"]), data)
        require(not points or points[-1].t < point.t, "budgets out of order")
        points.append(point)
    require(bool(points), "empty certificate")
    return points


def cover(m, points):
    """Prove a uniform bound on the error of interpolating the upper column."""
    require(points[0].t == 0, "missing initial point")
    floor_value = Q(1, m)
    worst = points[-1].upper - floor_value  # Constant continuation on the right.
    for u, v in pairwise(points):
        require(u.t < v.t, "nonincreasing budget")
        lines = [(u.intercept, u.penalty), (v.intercept, v.penalty), (floor_value, Q(0))]
        tests = [u.t, v.t]
        for (a, b), (c, d) in combinations(lines, 2):
            if b != d:
                cross = (a - c) / (b - d)
                if u.t < cross < v.t:
                    tests.append(cross)
        # The difference is affine between successive crossings.
        for t in tests:
            upper = u.upper + (v.upper - u.upper) * (t - u.t) / (v.t - u.t)
            lower = max(a - b * t for a, b in lines)
            require(lower <= upper, "inconsistent interpolation")
            worst = max(worst, upper - lower)
    require(worst < TOL, "incomplete coverage")
    return worst


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("m", type=int)
    cli.add_argument("budget", help="rational t, or 'all' for a uniform error bound")
    cli.add_argument("file", type=Path)
    args = cli.parse_args()
    points = read(args.m, args.file)
    if args.budget == "all":
        gap = cover(args.m, points)
        print("All budgets checked, uniform gap at most", decimal(outward(0, gap, PLACES)[1]))
    else:
        t = Q(args.budget)
        point = next((p for p in points if p.t == t), None)
        require(point is not None, "requested budget missing")
        print(f"Phi_{args.m}({t}) in [{decimal(point.lower)}, {decimal(point.upper)}]")


if __name__ == "__main__":
    main()
