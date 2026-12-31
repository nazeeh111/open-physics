#!/usr/bin/env python3
"""Rational adaptive mesh for *modified* inputs.

Input JSON has a list named projections of [abscissa, multiplicity] rows,
and a rational width h. Abscissas and h are integers or rational strings.
Roots may have arbitrary imaginary parts. This program certifies the mesh
geometry. It does not compute the asymptotic factorization or a bias bound.
"""

from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction as F
from itertools import accumulate
import json
from math import isqrt
from pathlib import Path


def rational(v):
    if type(v) not in (int, str):
        raise ValueError("use integers or strings for rational numbers")
    return F(v)


def problem(data):
    """Return N, h and sorted unique clamped abscissas."""
    width = rational(data["h"])
    points = set()
    n = 0
    for a, k in data["projections"]:
        if type(k) is not int or k <= 0:
            raise ValueError("multiplicities must be positive integers")
        n += k
        points.add(max(F(-1), min(F(1), rational(a))))
    if n < 2 or not F(1, n) <= width <= 1:
        raise ValueError("require N >= 2 and 1/N <= h <= 1")
    return n, width, sorted(points)


def offset(n, h, x):
    # Round sqrt(1-x^2) up to the grid 1/(4N).
    q = 4*n
    t = q*q*(1-x*x)
    k = isqrt(t.numerator // t.denominator)
    k += int(k*k < t)
    if not (k == 0 and t == 0 or (k-1)**2 < t <= k*k):
        raise ArithmeticError("square-root enclosure failed")
    return h*(F(k, q) + F(1, n))


def envelope(n, h, xs):
    """Minimum of clipped cones via one predecessor and one successor."""
    v = [offset(n, h, x) for x in xs]
    left = list(accumulate((y-x for x, y in zip(xs, v)), min))
    right = list(accumulate((y+x for x, y in zip(xs[::-1], v[::-1])), min))[::-1]

    def value(t):
        i = bisect_left(xs, t)
        ans = F(1)
        if i:
            ans = min(ans, t+left[i-1])
        if i < len(xs):
            ans = min(ans, right[i]-t)
        return ans
    return value


def copies(n):
    # Twice a slowly diverging integer, evaluated without floating point.
    return 2*max(1, (n.bit_length()-1).bit_length())


def make(data):
    n, h, xs = problem(data)
    w = envelope(n, h, xs)
    stack = [(F(0), F(2))]
    cells = []
    while stack:
        center, length = stack.pop()
        if 4*length <= w(center):
            cells.append([str(center), str(length/50000)])
            continue
        stack.append((center + length/4, length/2))
        stack.append((center - length/4, length/2))
    return {
        "format": "graded-mesh-v1", "degree_before": n, "width": str(h),
        "copies_per_center": copies(n),
        "degree_after": n+copies(n)*len(cells),
        "added_locations": cells,
    }


def require(test, message):
    if not test:
        raise ValueError(message)


def verify(data, record):
    """Check a partition directly, without rerunning the subdivision."""
    n, h, xs = problem(data)
    mult = copies(n)
    rows = record["added_locations"]
    require(type(rows) is list and len(rows) >= 8, "invalid location list")
    wanted = {
        "format": "graded-mesh-v1", "degree_before": n, "width": str(h),
        "copies_per_center": mult, "degree_after": n+mult*len(rows),
        "added_locations": rows,
    }
    require(record == wanted and
            all(type(record[k]) is type(t) for k, t in wanted.items()), "header")
    offsets = [offset(n, h, x) for x in xs]

    def w(t):
        return min(F(1), min(y+abs(t-x) for x, y in zip(xs, offsets)))

    boundary = F(-1)
    previous = None
    cache = {}
    for row in rows:
        require(type(row) is list and len(row) == 2, "row shape")
        center, height = map(rational, row)
        s = 50000*height
        require(s > 0 and center-s/2 == boundary, "tiling")
        require(boundary+s <= 1, "outside interval")
        count = 2/s
        require(count.denominator == 1 and count.numerator.bit_count() == 1, "length")
        position = (boundary+1)/s
        require(position.denominator == 1, "dyadic alignment")
        if center not in cache:
            cache[center] = w(center)
        require(4*s <= cache[center], "stopping comparison")
        parent = center + (s/2 if position.numerator % 2 == 0 else -s/2)
        if parent not in cache:
            cache[parent] = w(parent)
        require(8*s > cache[parent], "parent should have stopped")
        require(s >= h/(10*n), "smallest width")
        r = s/5000
        if previous:
            t, r0 = previous
            require(1000*max(r, r0) <= center-t <= 12000*min(r, r0), "grading")
        previous = center, r
        boundary += s
    require(boundary == 1, "right endpoint")
    # Verify local coverage at every supplied abscissa.
    centers = [(rational(row[0]), 10*rational(row[1])) for row in rows]
    for x, y in zip(xs, offsets):
        require(min(abs(x-c)+r for c, r in centers) <= y, "projection coverage")
    return n, len(rows), n+len(rows)*mult


def write(record, filename):
    encoded = json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n"
    Path(filename).write_text(encoded, encoding="utf-8")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("operation", choices=["make", "verify"])
    ap.add_argument("input", type=Path)
    ap.add_argument("certificate", type=Path)
    args = ap.parse_args()
    data = json.loads(args.input.read_text(encoding="utf-8"))
    if args.operation == "make":
        write(make(data), args.certificate)
    record = json.loads(args.certificate.read_text(encoding="utf-8"))
    n, k, n2 = verify(data, record)
    print(f"verified geometry for {k} locations, degree {n} to {n2}")


if __name__ == "__main__":
    main()
