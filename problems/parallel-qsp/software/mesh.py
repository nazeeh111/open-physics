#!/usr/bin/env python3
"""Find sparse sublists for the angular mesh theorem, with a separate integer replay."""

from argparse import ArgumentParser
from math import asinh, atan2, isqrt, pi, sqrt
from pathlib import Path

from mesh_check import check
from solve import save
from verify import certify_layers, coefficients, read, require


def angles(B, z):
    x, y = z
    left = isqrt((x + B) ** 2 + y**2)
    right = isqrt((x - B) ** 2 + y**2)
    # Work with 1 +/- cos and cosh - 1 before converting to binary64.
    c = max(-2 * B, min(2 * B, left - right))
    a = 2 * atan2(sqrt((2 * B - c) / B), sqrt((2 * B + c) / B))
    h = max(0, min(48 * B, left + right - 2 * B))
    return a, 2 * asinh(sqrt(h / (4 * B)))


def paths(B, roots):
    # Directed dynamic program. In sorted order each new last point leaves
    # the earlier gaps unchanged. Multiplicity cannot improve the mesh.
    indices = {}
    for i, z in enumerate(roots):
        indices.setdefault(z, i)
    pts = sorted((*angles(B, z), i) for z, i in indices.items())
    result = [(pi, ())]
    state = [(0.0, 0.0, ())]
    for _ in pts:
        nxt = []
        for j, (a, h, i) in enumerate(pts):
            value, prev = min((max(v, h, a - u), p) for u, v, p in state[: j + 1])
            nxt.append((a, value, prev + (i,)))
        result.append(min([result[-1]] + [(max(v, pi - u), p) for u, v, p in nxt]))
        # Keep the left endpoint available. The next pass allows one
        # additional occurrence, including when the best path is shorter.
        state = [(0.0, 0.0, ())] + nxt
    return result + [result[-1]] * (len(roots) - len(pts))


def encode_coefficient(x, r):
    try:
        return str(r)
    except ValueError:
        # A short exact scientific-notation input can expand into
        # more decimal digits than Python permits in str(int).
        if type(x) in (str, int):
            return x
        raise


def solve(poly, root_data=None):
    r = coefficients(poly)
    require(len(r) > 1 and len(r) % 2 and r[-1] > 0, "degree or leading sign")
    if root_data is None:
        from algebra import isolate

        root_data = isolate(r, 144)
    B, roots = certify_layers(r, root_data)
    e = 43
    blocks = []
    for j, (cost, path) in enumerate(paths(B, roots)):
        t = round(cost * (1 << e))
        if blocks and abs(t - blocks[-1]["lo"] - 128) <= 8:
            blocks[-1]["through"] = j
        else:
            blocks.append(
                {"through": j, "lo": t - 128, "hi": t + 128, "path": list(path)}
            )
    doc = {
        "format": "pqsp-mesh-1",
        "polynomial": [encode_coefficient(x, v) for x, v in zip(poly, r, strict=True)],
        "roots": root_data,
        "exponent": e,
        "blocks": blocks,
    }
    check(doc, r)
    return doc


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument(
        "poly", help="nonconstant rational polynomial as ascending JSON coefficients"
    )
    a.add_argument("output", type=Path)
    args = a.parse_args()
    poly = read(args.poly)
    coefficients(poly)
    if args.output.exists():
        check(read(args.output), poly)
        print("Existing certificate matches.")
    else:
        doc = solve(poly)
        save(doc, args.output)
        print("Verified", len(doc["blocks"]), "brackets covering every budget.")


if __name__ == "__main__":
    main()
