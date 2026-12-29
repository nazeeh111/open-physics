#!/usr/bin/env python3
"""Certify the best angular mesh for every sublist size. Integer arithmetic only."""

from argparse import ArgumentParser
from functools import lru_cache
from math import factorial, isqrt

from verify import certify_layers, coefficients, integer, read, require

# Bound pi by Machin's identity using the signs of the next terms.
UNIT = 1 << 200


def atan_inverse(d):
    a = b = 0
    for j in range(48):
        den = (2 * j + 1) * d ** (2 * j + 1)
        n = (-1) ** j * UNIT
        a += n // den
        b -= (-n) // den
    # The next term is positive, less than a unit.
    require(97 * d**97 > UNIT, "arctangent series too short")
    return a, b + 1


def pi_bracket():
    a, b = atan_inverse(5)
    c, d = atan_inverse(239)
    return 16 * a - 4 * d, 16 * b - 4 * c


@lru_cache(maxsize=512)
def cutoffs(tick, scale):
    """At x=tick/scale radians, enclose cos(min(x,pi)) and cosh(x)."""
    require(0 <= tick <= 4 * scale, "bad angle")
    # Even powers through degree 96. Both absolute tails fit in one unit.
    require(2 * UNIT * 4**98 < factorial(98), "Taylor series too short")
    a, b, h, k = -1, 1, -1, 1
    num, den = UNIT, 1
    for j in range(49):
        v = num * (-1) ** j
        a += v // den
        b -= (-v) // den
        h += num // den
        k -= (-num) // den
        num *= tick**2
        den *= scale**2 * (2 * j + 1) * (2 * j + 2)
    p, q = pi_bracket()
    if tick * UNIT >= q * scale:
        a = b = -UNIT
    elif tick * UNIT >= p * scale:
        a = -UNIT
    return a, b, h, k


def coordinates(B, center):
    """All bounds in units 1/(2B). Distances are 1-Lipschitz."""
    x, y = center
    right = isqrt((x - B) ** 2 + y**2)
    left = isqrt((x + B) ** 2 + y**2)
    c, h = left - right, left + right
    lo, hi = max(-2 * B, c - 9), min(2 * B, c + 9)
    require(lo <= hi, "empty cosine interval")
    worst = max(abs(lo), abs(hi))
    best = max(lo, -hi, 0)
    low = isqrt(4 * B**2 - worst**2)
    high = isqrt(4 * B**2 - best**2) + 1
    return (lo, hi, low, high, max(2 * B, h - 8), h + 10)


def edges(coords):
    # trigonometric dot product with a nonnegative sine on [0,pi]
    def bounds(a, b):
        cs = [x * y for x in a[:2] for y in b[:2]]
        return min(cs) + a[2] * b[2], max(cs) + a[3] * b[3]

    return [[bounds(a, b) for b in coords] for a in coords]


def distance(D, coords, dots, tick, scale):
    """Optimistic graph. Every true admissible edge and vertex is present."""
    lower, _, _, upper = cutoffs(tick, scale)
    left, right = len(coords) - 2, len(coords) - 1
    unused = {j for j, x in enumerate(coords) if x[4] * UNIT <= upper * D}
    unused.discard(left)
    layer = {left}
    count = 0
    while layer:
        new = {
            j
            for j in unused
            if any(dots[i][j][1] * UNIT >= lower * D**2 for i in layer)
        }
        if right in new:
            return count
        unused -= new
        layer = new
        count += 1
    return len(coords)


def check(doc, expected=None, bits=30):
    """Return the outward brackets in integer ticks, indexed by allowed count."""
    require(doc["format"] == "pqsp-mesh-1", "unknown mesh record")
    r = coefficients(doc["polynomial"])
    require(len(r) > 1 and len(r) % 2 and r[-1] > 0, "degree or leading sign")
    if expected is not None:
        require(r == coefficients(expected), "wrong polynomial")
    B, centers = certify_layers(r, doc["roots"])
    D, n = 2 * B, len(centers)
    coords = [coordinates(B, z) for z in centers]
    coords += [(c, c, 0, 0, D, D) for c in (D, -D)]
    dots = edges(coords)
    e = integer(doc["exponent"], 1)
    require(integer(bits, 1) <= e <= 100, "invalid tick precision")
    scale = 1 << e
    blocks = doc["blocks"]
    require(type(blocks) is list and blocks, "missing path records")
    bounds = []
    for block in blocks:
        last = integer(block["through"], len(bounds))
        require(last <= n, "too many rows")
        lo, hi = integer(block["lo"], 0), integer(block["hi"], 1)
        require(0 < hi - lo <= scale >> bits and hi <= 4 * scale, "accuracy")
        require(distance(D, coords, dots, lo, scale) > last, "path at lower end")
        path = block["path"]
        require(type(path) is list and len(path) <= len(bounds), "path length")
        require(all(integer(j, 0) < n for j in path), "unknown root")
        require(len(set(path)) == len(path), "repeated occurrence")
        _, c, h, _ = cutoffs(hi, scale)
        require(all(coords[j][5] * UNIT <= h * D for j in path), "root too high")
        for u, v in zip([n] + path, path + [n + 1]):
            require(dots[u][v][0] * UNIT >= c * D**2, "gap too large")
        bounds.extend([(lo, hi)] * (last + 1 - len(bounds)))
    require(len(bounds) == n + 1, "missing budget")
    return scale, bounds


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument("proof")
    a.add_argument("--poly", help="JSON coefficient array in ascending powers")
    a.add_argument("--bits", type=int, default=30)
    args = a.parse_args()
    scale, rows = check(
        read(args.proof),
        coefficients(read(args.poly)) if args.poly is not None else None,
        args.bits,
    )
    print("maximum number of roots,lower ticks,upper ticks,ticks per radian")
    for j, (lo, hi) in enumerate(rows):
        print(f"{j},{lo},{hi},{scale}")


if __name__ == "__main__":
    main()
