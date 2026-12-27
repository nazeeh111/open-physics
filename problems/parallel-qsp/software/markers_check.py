#!/usr/bin/env python3
"""Verify a continuous cover and a disjoint family of witness intervals."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import factorial, prod

from verify import certify_layers, coefficients, integer, read, require, upper_check


def distances(z, x, plus):
    if plus:
        return [(abs(x - a) + 4) ** 2 + (b + 4) ** 2 for a, b in z]
    return [max(abs(x - a) - 4, 0) ** 2 + max(b - 4, 0) ** 2 for a, b in z]


def instance(core, expected=None):
    # The proof of a partition, if included in this file, is irrelevant here.
    r = coefficients(core["polynomial"])
    require(
        len(r) > 1 and r[-1] > 0 and len(r) % 2, "positive leading coefficient required"
    )
    if expected is not None:
        require(r == coefficients(expected), "input mismatch")
    B, z = certify_layers(r, core["roots"])
    whole = core["job"]["whole"]
    S = 1 << (integer(core["job"]["accuracy"], 5) + 4 * len(z) + 20)
    lo, hi, x = map(integer, whole)
    require(0 < lo <= hi and abs(x) <= B, "bad norm record")
    scale = B ** (2 * len(z))
    require(lo * scale <= S * prod(distances(z, x, False)), "bad input lower bound")
    upper_check(z, B, S, hi)
    # Subsequent terms of exp(2) after index 40 have ratio at most 2/42.
    e2 = sum(Q(2**i, factorial(i)) for i in range(41))
    upper = e2 + Q(2**41, factorial(41)) * Q(42, 40)
    return B, z, int(e2 * scale * lo / S), -int(-(upper * scale * hi / S) // 1)


def coverage(B, z, threshold, points, max_boxes):
    """Upper bound for all real x without locating a stationary point."""
    count = 0
    todo = [(-B, B)]
    while todo:
        count += 1
        require(count <= max_boxes, "cover budget exceeded")
        l, r = todo.pop()
        mid = (l + r) // 2
        b = min(points, key=lambda a: abs(mid - a))
        # For fixed true root, the difference is affine in x.
        u = max((x - b) ** 2 - min(distances(z, x, False)) for x in (l, r))
        if u <= 0:
            continue
        if u <= B * B:
            vals = zip(distances(z, l, True), distances(z, r, True))
            if prod(max(a, c) + u for a, c in vals) <= threshold:
                continue
        require(l < mid < r, "uncovered interval or insufficient precision")
        todo.extend(((l, mid), (mid, r)))
    return count


def check(core, doc, expected=None, optimal=False, max_boxes=100000):
    require(doc["format"] == "pqsp-markers-1", "unknown marker proof")
    B, z, lo, hi = instance(core, expected)
    require(
        integer(doc["B"], 1) == B
        and coefficients(doc["polynomial"]) == coefficients(core["polynomial"]),
        "wrong marker input",
    )
    points = doc["points"]
    require(
        type(points) is list and points and all(abs(integer(y)) <= B for y in points),
        "marker domain",
    )
    bound = None
    for x, v in doc["witness"]:
        require(abs(integer(x)) <= B and integer(v, 1), "bad witness")
        require(bound is None or x - v > bound, "witness intervals overlap")
        bound = x + v
        height = v * v - min(distances(z, x, True))
        require(
            height >= B * B
            or (height >= 0 and prod(a + height for a in distances(z, x, False)) >= hi),
            "small witness radius",
        )
    m = len(doc["witness"])
    boxes = coverage(B, z, lo, points, max_boxes)
    require(
        0 < m <= len(points) and (not optimal or m == len(points)),
        "marker count unresolved",
    )
    return dict(lower=m, upper=len(points), boxes=boxes)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("instance")
    p.add_argument("proof")
    p.add_argument("--input")
    p.add_argument("--optimal", action="store_true")
    arg = p.parse_args()
    raw = read(arg.instance)
    expected = read(arg.input) if arg.input else None
    print(check(raw.get("core", raw), read(arg.proof), expected, arg.optimal))


if __name__ == "__main__":
    main()
