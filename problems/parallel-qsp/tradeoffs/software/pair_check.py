"""Verify a degree-two assignment by charging each root a rational price.

For any admissible singleton or pair, the product of prices must fit below
one point evaluation of its true squared modulus. No matching solver is
used here. All possible allocations, including those with unused slots,
are therefore covered.
"""
import argparse
from fractions import Fraction as Q
from math import prod
from itertools import combinations
import json
import check
from check import insist, rational, load


def floor_at(pt, x):
    """Lower bound using squared distance to a center minus a linear error."""
    a, b, r = pt
    signal = (a-x)**2+b*b
    return max(Q(0), signal-2*r*(abs(a-x)+b))


def verify(inp, cert):
    k, q, target = check.target(inp)
    insist(q == 2 and cert["kind"] == "product", "quadratic capacity required")
    s = check.polynomial(cert["polynomial"], 4*k)
    insist(s == target and cert.get("variant") == "exact",
           "matching optimality requires the exact target")
    bounds = check.verify(inp, cert)
    points = check.root_list(s, cert["roots"])
    dual = cert["dual"]
    prices = [rational(x) for x in dual["prices"]]
    n = len(points)
    insist(len(prices) == n and all(p > 0 for p in prices), "price vector")
    probes = [rational(x) for x in dual["probes"]]
    insist(len(probes) == n*(n-1)//2 and all(abs(x) <= 1 for x in probes), "pair probes")
    for point, p in zip(points, prices):
        insist(p <= max(floor_at(point, t) for t in (-1, 1)), "singleton cover")
    for (i, j), x in zip(combinations(range(n), 2), probes):
        insist(prices[i]*prices[j] <= floor_at(points[i], x)*floor_at(points[j], x),
               "pair cover")
    lower = max(bounds["response_norm"][0], s[-1]*prod(prices))
    upper = bounds["amplitude"][1]
    insist(0 < lower <= upper, "inconsistent lower and upper bounds")
    ratio = upper/lower
    insist(ratio <= rational(dual["max_ratio"]), "assignment guarantee exceeded")
    return dict(optimal_raw_squared=(lower, upper), ratio_squared=ratio,
                normalized_K2=(max(1, lower/bounds["response_norm"][1]),
                               upper/bounds["response_norm"][0]),
                implemented=bounds["implemented"], rounding=bounds["rounding"],
                bias=bounds["bias"], compiled_depth_upper=2*q,
                choice=bounds["choice"], alternatives=bounds["alternatives"])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input")
    ap.add_argument("proof")
    arg = ap.parse_args()
    print(json.dumps(check.summary(verify(load(arg.input), load(arg.proof)), 45), indent=2))
