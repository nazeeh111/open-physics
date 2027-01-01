"""Certify balanced splits of small Gaussian-rational lists.

Use Python 3.10 or later. All decisions use integers and rational numbers.
The two real projections of a power are checked by an independent coefficient
identity. Verification replays the bounds and checks the whole JSON report.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from math import comb, lcm
from pathlib import Path

CASES = Path(__file__).resolve().parents[1] / "cases"


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def unique(pairs):
    data = {}
    for k, v in pairs:
        require(k not in data, "duplicate JSON key")
        data[k] = v
    return data


def parse(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def rational(value):
    require(type(value) in (str, int), "expected an integer or rational string")
    return Q(value)


def labels(data):
    require(type(data) is dict and set(data) == {"k", "q", "sites"} and
            type(data["k"]) is int and data["k"] == 2 and
            type(data["q"]) is int and data["q"] > 0 and type(data["sites"]) is list,
            "expected k=2, positive q and a site list")
    rows = []
    for row in data["sites"]:
        require(type(row) is list and len(row) in (2, 3) and
                type(row[-1]) is int and 0 < row[-1] <= 2*data["q"], "bad site")
        a = rational(row[0])
        b = abs(rational(row[1])) if len(row) == 3 else Q(0)
        rows.extend([(a, b)] * row[-1])
    require(len(rows) == 2*data["q"], "incorrect total")
    return rows


def multiply(a, b):
    """Unnormalized coefficients in the basis (1-u)^(n-j) u^j."""
    result = [0] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            result[j+k] += x*y
    return result


def add(a, b, sign=1):
    require(len(a) == len(b), "unequal degrees")
    return [x + sign*y for x, y in zip(a, b)]


def root_product(roots, group):
    re, im, absolute = [1], [0], [1]
    scale = 1
    for i in group:
        x, y = roots[i-1]
        d = lcm(x.denominator, y.denominator)
        a, b = int(x*d), int(y*d)
        c = [-d-a, d-a]
        s = [-b, -b]
        re, im = (add(multiply(re, c), multiply(im, s), -1),
                  add(multiply(re, s), multiply(im, c)))
        # Separate multiplication of the squared distances.
        absolute = multiply(absolute, [c[0]**2+b*b, 2*(c[0]*c[1]+b*b), c[1]**2+b*b])
        scale *= d
    return re, im, absolute, scale


def projections(re, im, absolute, power):
    require(type(power) is int and power > 0, "positive integer power required")
    x, y, a = [1], [0], [1]
    for _ in range(power):
        x, y = (add(multiply(x, re), multiply(y, im), -1),
                add(multiply(x, im), multiply(y, re)))
        a = multiply(a, absolute)
    first, second = add(x, y), add(x, y, -1)
    require(add(multiply(first, first), multiply(second, second)) == [2*z for z in a],
            "projection identity failed")
    return first, second


def halves(row):
    """Integer midpoint subdivision, multiplying each child by 2^degree."""
    left, right = [], []
    while row:
        k = len(row)-1
        left.append(row[0] << k)
        right.append(row[-1] << k)
        row = [x+y for x, y in zip(row, row[1:])]
    return left, right[::-1]


def norm_bounds(poly, denominator, tolerance=10**9):
    """Global lower and upper bounds for the absolute norm on [-1,1]."""
    n = len(poly)-1
    factors = [comb(n, j) for j in range(n+1)]
    scale = lcm(*factors)
    row = [x*(scale//k) for x, k in zip(poly, factors)]
    stack = [(row, denominator*scale, 0)]
    low = high = Q(0)
    cells = depth = 0
    while stack:
        row, scale, level = stack.pop()
        low = max(low, Q(max(abs(row[0]), abs(row[-1])), scale))
        upper = Q(max(map(abs, row)), scale)
        if upper*tolerance <= low*(tolerance+1):
            high = max(high, upper)
            cells += 1
            depth = max(depth, level)
        else:
            require(level < 160, "subdivision limit exceeded")
            stack.extend((child, scale << n, level+1) for child in halves(row))
    require(0 < low <= high and high*tolerance <= low*(tolerance+1), "bad enclosure")
    return low, high, cells, depth


def floor_scaled(v, degree, places):
    target = v.numerator*10**(places*degree)//v.denominator
    low, high = 0, 1
    while high**degree <= target:
        high *= 2
    while low+1 < high:
        mid = (low+high)//2
        if mid**degree <= target:
            low = mid
        else:
            high = mid
    return low


def interval(lower, upper, degree, places=7):
    require(0 < lower <= upper, "bad powers")
    def render(k):
        return f"{k//10**places}.{k%10**places:0{places}d}"
    return [render(floor_scaled(lower, degree, places)),
            render(floor_scaled(upper, degree, places)+1)]


def solve(data, power):
    roots = labels(data)
    n = len(roots)
    all_indices = tuple(range(1, n+1))
    groups = [(1,) + tail for tail in combinations(all_indices[1:], n//2-1)]
    counts = {"direct": 0, "projected": 0}
    depths = dict(counts)

    def bound(poly, denominator, kind):
        lo, hi, cells, depth = norm_bounds(poly, denominator)
        counts[kind] += cells
        depths[kind] = max(depths[kind], depth)
        return lo, hi

    def block(group):
        re, im, ab, d = root_product(roots, group)
        a, b = bound(ab, d*d, "direct")
        first, second = projections(re, im, ab, power)
        c, e = bound(first, d**power, "projected")
        f, g = bound(second, d**power, "projected")
        h, j = max(c, f), max(e, g)
        # The first pair bounds ||F||^2. The second bounds ||F||^(2 power).
        require(h*h <= 2*b**power and a**power <= j*j, "disjoint checks")
        return (a, b), (h*h/2, j*j)

    whole = block(all_indices)
    products = {}
    for group in groups:
        first = block(group)
        second = block(tuple(i for i in all_indices if i not in group))
        products[group] = [(a*c, b*d) for (a, b), (c, d) in zip(first, second)]

    methods = {}
    for j, (kind, deg) in enumerate([("direct", 2), ("projected", 2*power)]):
        best = min(groups, key=lambda g: products[g][j][1])
        lo, hi = products[best][j]
        others = [products[g][j][0] for g in groups if g != best]
        methods[kind] = {
            "best_upper_bound_group": list(best),
            "unique_minimum_proved": not others or hi < min(others),
            "cost_of_group": interval(lo/whole[j][1], hi/whole[j][0], deg),
            "other_costs_at_least": (interval(min(others)/whole[j][1],
                                              min(others)/whole[j][1], deg)[0]
                                     if others else None),
            "terminal_intervals": counts[kind],
            "maximum_depth": depths[kind],
        }
    return {"labels": n, "unordered_splits": len(groups), "power": power,
            "real_polynomial_degree": n*power, "methods": methods}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, nargs="?", default=CASES/"band.json")
    parser.add_argument("--power", type=int, default=8)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    result = solve(parse(args.input), args.power)
    output = json.dumps(result, indent=2) + "\n"
    if args.verify:
        require(args.verify.read_text(encoding="utf-8") == output, "report differs")
        print("Verified both enclosures and all allocation comparisons")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
