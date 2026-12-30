"""Negative tests and exact small binomial checks for the finite example."""

import json
from fractions import Fraction as Q
from math import comb

from row_estimate import COIN, N, estimate
from row_lower import lower
from row_mass import UNIT, require, strip
from row_upper import LEFT, TABLE, node


def rejected(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise ValueError(f"invalid arguments accepted by {f.__name__}")


def compare():
    # Rescale by the true mode mass before comparing with integer bounds.
    runs = 0
    for n in (3, 4, 11, 24):
        for b in range(2, 10):
            for a in range(1, b):
                exact = [comb(n, j) * a**j * (b - a) ** (n - j) for j in range(n + 1)]
                mass = [Q(UNIT * t, max(exact)) for t in exact]
                for radius in {1, n // 2, n - 1}:
                    s, lo, hi, l, h, rest = strip(n, a, b, radius)
                    check = mass[s : s + len(lo)]
                    for x, y, z in zip(lo, check, hi, strict=True):
                        require(x <= y <= z, "point mass")
                    require(l <= sum(mass) <= h, "normalizer")
                    require(0 <= sum(mass) - sum(check) <= rest, "omission")
                    runs += 1
    return runs


def malformed():
    # This also checks that the branches reject booleans as integers.
    tests = [
        (lower, N, ()),
        (lower, N, (-1, -1)),
        (lower, N, (True, 1)),
        (lower, N, (1, 0)),
        (lower, N, (1, 1.0)),
        (lower, N, [1] * 18),
        (lower, True, (1, 1)),
        (strip, 17, True, 2, 3),
        (strip, 17, 1, 3.0, 3),
        (strip, 17, 3, 3, 4),
        (estimate, 0, 0, 0),
        (estimate, N + 1, 0, 0),
        (estimate, 1, COIN, 0),
        (estimate, 1, 0, -1),
        (estimate, True, 0, 0),
        (estimate, 1, False, 0),
    ]
    left, right = json.loads(TABLE.read_text(encoding="utf-8"))[0]
    node(LEFT, (left, right))
    tests.extend([
        (node, LEFT, (True, right)),
        (node, LEFT, (left, 0)),
        (node, LEFT, (right, left)),
        (node, LEFT, (left - 64 * (1 << 20), right)),
    ])
    for args in tests:
        rejected(*args)
    return len(tests)


if __name__ == "__main__":
    print("Exact binomial comparisons", compare())
    print("Malformed cases rejected", malformed())
