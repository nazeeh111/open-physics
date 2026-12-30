"""Exact interval certificates for two families with one exceptional root.

Run with Python 3.10 or newer. No external libraries or floating-point
operations enter the certificate comparisons. Without --write, the case
records and plot coordinates must agree with a complete recomputation.
"""

import argparse
from fractions import Fraction as F
from math import comb, isqrt, lcm
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TEX_ROOT = ROOT.parent if ROOT.name == "anc" else ROOT
H = F(1, 5)
DEN = 1 << 48
DEGREES = (16, 32, 64, 128)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def distance(x, a, h):
    return (x - a) ** 2 + h ** 2


def parity_ratio(a):
    return distance(1, -a, 1) / distance(-1, -a, 1)


def quadratic(s, a):
    return (a * a + H * H) ** 2 - 2 * (a * a - H * H) * s + s * s


def choose(n, interior):
    """A dyadic lower bracket for the parameter specified in the paper."""
    if interior:
        def ok(x):
            return (quadratic(0, x) / quadratic(1, x)) ** (n // 2 - 1) <= n
        lo, hi = 7 * DEN // 10, 83 * DEN // 100
    else:
        def ok(x):
            return parity_ratio(x) ** (n - 1) <= n * n
        lo, hi = 0, DEN // 4
    require(ok(F(lo, DEN)) and not ok(F(hi, DEN)), "failed initial bracket")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(F(mid, DEN)):
            lo = mid
        else:
            hi = mid
    require(ok(F(lo, DEN)) and not ok(F(hi, DEN)), "failed final bracket")
    return F(lo, DEN)


def certify_peak(factors, lower, upper, peak, depth=0):
    """Bound a product of quadratic powers by peak on [lower,upper].

    If t=(x-lower)/(upper-lower), multiply the unnormalized Bernstein
    coefficients for powers of t^i (1-t)^(d-i). A single common denominator
    keeps the coefficient convolution in integer arithmetic.
    """
    y = (lower + upper) / 2
    product = [1]
    scale = 1
    for fn, count in factors:
        left, right = fn(lower), fn(upper)
        coeff = (left, 4 * fn(y) - left - right, right)
        den = lcm(*(v.denominator for v in coeff))
        a, b, c = (int(v * den) for v in coeff)
        for _ in range(count):
            result = [0] * (len(product) + 2)
            for i, value in enumerate(product):
                result[i] += value * a
                result[i + 1] += value * b
                result[i + 2] += value * c
            product = result
            scale *= den
    d = len(product) - 1
    if all(value * peak.denominator <= peak.numerator * scale * comb(d, i)
           for i, value in enumerate(product)):
        return 1
    require(depth < 14, "inconclusive Bernstein bound")
    return (certify_peak(factors, lower, y, peak, depth + 1) +
            certify_peak(factors, y, upper, peak, depth + 1))


def nearest_root(value, order=4, scale=10 ** 6):
    """Nearest decimal of a nonnegative square or fourth root."""
    require(value >= 0 and order in (2, 4), "unsupported radical")
    k = value.numerator * scale ** order // value.denominator
    t = isqrt(k)
    if order == 4:
        t = isqrt(t)
    if (2 * t + 1) ** order * value.denominator <= value.numerator * (2 * scale) ** order:
        t += 1
    return t


def decimal(value):
    return f"{value // 10 ** 6}.{value % 10 ** 6:06d}"


def endpoint(n):
    a = choose(n, False)
    m = n // 2
    d = lambda x: distance(x, -a, 1)
    e = lambda x: (1 - x) ** 2
    pd = n - 1
    peak = e(-1) * d(-1) ** pd
    fpeak = e(-1) * d(-1) ** (m - 1)
    gpeak = d(1) ** m
    leaves = certify_peak(((d, pd), (e, 1)), F(-1), F(1), peak)
    leaves += certify_peak(((d, m - 1), (e, 1)), F(-1), F(1), fpeak)
    require(d(1) > d(-1), "wrong ordinary endpoint")
    cost4 = (fpeak * gpeak / peak) ** 2
    require(cost4 == parity_ratio(a) ** (2 * m), "endpoint split mismatch")
    record = dict(n=n, family="endpoint", numerator=int(a * DEN),
                  allocations=1, leaves=leaves, K=decimal(nearest_root(cost4)))
    return record, lambda x: (e(x) * d(x) ** pd / peak, d(x) ** m / gpeak)


def interior_case(n):
    require(n % 4 == 0, "the balanced interior witness requires n divisible by four")
    a = choose(n, True)
    q = lambda s: quadratic(s, a)
    e = lambda s: s * (s + 1)
    m, l = n // 2, n // 2 - 1
    f, g = (l - 1) // 2, (l + 1) // 2
    peak = e(1) * q(1) ** l
    fpeak = e(1) * q(1) ** f
    gpeak = q(0) ** g
    require(q(0) > q(1) > 0, "wrong paired endpoints")
    leaves = certify_peak(((q, l), (e, 1)), F(0), F(1), peak)
    leaves += certify_peak(((q, f), (e, 1)), F(0), F(1), fpeak)
    ratio = q(0) / q(1)
    cost4 = (fpeak * gpeak / peak) ** 2
    require(cost4 == ratio ** m, "interior split mismatch")
    balance = distance(1, -a, H) / distance(1, a, H)
    total = 0
    for j in (0, 1):
        for u in range(l + 1):
            v = m - j - u
            if not 0 <= v <= l:
                continue
            # G omits x. Evaluate it at zero, then F=P/G at its better end.
            lower4 = ratio ** (u + v) * balance ** abs(u - v) / (4 ** j)
            require(lower4 >= cost4, "an allocation is not certified")
            total += 1
    require(total == n - 1, "allocation count mismatch")
    record = dict(n=n, family="interior", numerator=int(a * DEN),
                  allocations=total, leaves=leaves, K=decimal(nearest_root(cost4)))
    return record, lambda x: (e(x*x) * q(x*x) ** l / peak, q(x*x) ** g / gpeak)


def curve(name, evaluate):
    """Return exact rational samples rounded to plots in unit coordinates."""
    points = [[], []]
    for i in range(-128, 129):
        x = (1 if i >= 0 else -1) * (1 - F(128 - abs(i), 128) ** 2)
        for j, value in enumerate(evaluate(x)):
            require(0 <= value <= 1, "outside normalized range")
            y = nearest_root(value, order=2, scale=10 ** 5)
            t = (x + 1) / 2
            u = (2 * t.numerator * 10 ** 5 + t.denominator) // (2 * t.denominator)
            points[j].append(f"({u // 100000}.{u % 100000:05d},{y // 100000}.{y % 100000:05d})")
    chunks = []
    for label, data in zip(("Product", "Omit"), points):
        lines = [" ".join(data[k:k + 5]) for k in range(0, len(data), 5)]
        chunks.append("\\def\\" + name + label + "{%\n" + "\n".join(lines) + "}\n")
    return "".join(chunks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the records and plot data")
    args = parser.parse_args()
    rows = []
    plots = "% Generated by software/examples.py from rational input data.\n"
    for n in DEGREES:
        for case, name in ((endpoint, "Edge"), (interior_case, "Inside")):
            row, evaluate = case(n)
            rows.append(row)
            print(row)
            if n == 32:
                plots += curve(name, evaluate)
    data = json.dumps({"denominator": DEN, "records": rows}, sort_keys=True, indent=2) + "\n"
    for file, text in (("cases/examples.json", data), ("profiles.tex", plots)):
        dest = (TEX_ROOT if file.endswith(".tex") else ROOT) / file
        if args.write:
            dest.write_text(text, encoding="utf-8")
        require(dest.read_bytes() == text.encode("utf-8"), "stale file " + file)
    print("Verified", len(rows), "instances,", sum(t["allocations"] for t in rows),
          "allocations and", sum(t["leaves"] for t in rows), "Bernstein intervals.")


if __name__ == "__main__":
    main()
