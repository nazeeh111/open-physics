#!/usr/bin/env python3
"""Verify a Vandermonde allocation and its continuous cost, independently of the heuristic."""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import prod

from verify import certify_layers, check, coefficients, integer, read, require


def verify_exchange(record, certificate, expected=None, threads=None):
    require(certificate["format"] == "pqsp-exchange-1", "exchange convention")
    k = integer(record["job"]["k"], 1)
    r = coefficients(record["polynomial"])
    B, roots = certify_layers(r, record["roots"])
    n = len(roots)
    m = (n+k-1)//k
    cells = certificate["padded"]
    require(len(cells) == k and all(len(c) == m for c in cells) and
            sorted(integer(i, 0) for c in cells for i in c) == list(range(m*k)),
            "invalid padded allocation")
    coords = [(integer(a), integer(b)) for a, b in certificate["points"]]
    scale = integer(certificate["scale"], 1)
    require(len(coords) == len(set(coords)) == m*k, "coincident proxies")
    if n:
        for (x, y), (u, v) in zip(roots, coords):
            # Radius plus l1 error majorizes Euclidean displacement.
            error = Q(4, B)+abs(Q(u, scale)-Q(x, B))+abs(Q(v, scale)-Q(y, B))
            require(error <= Q(1, 256*m**3), "proxy displacement")
        for j in range(n, k*m):
            require(coords[j] == ((128*m+j-n+1)*scale, 0), "invalid padding location")

    def row(x, g, omit):
        return prod((coords[x][0]-coords[i][0])**2+(coords[x][1]-coords[i][1])**2
                    for i in g if i != omit)

    def improves(a, b, x, y):
        # Cancel all unchanged pairs. Compare exactly to four times the
        # original squared determinant.
        return row(y, a, x)*row(x, b, y) > 4*row(x, a, x)*row(y, b, y)

    order = sorted(range(m*k), key=coords.__getitem__)
    old = [order[j*m:(j+1)*m] for j in range(k)]
    require(integer(certificate["swaps"], 0) == len(certificate["history"]), "step count")
    for x, y in certificate["history"]:
        integer(x, 0)
        integer(y, 0)
        a = next((g for g in old if x in g), None)
        b = next((g for g in old if y in g), None)
        require(a is not None and b is not None and a is not b and improves(a, b, x, y),
                "exchange lacks a strict gain")
        a[a.index(x)], b[b.index(y)] = y, x
    require(old == cells, "exchange history")
    for a, b in combinations(cells, 2):
        require(not any(improves(a, b, x, y) for x in a for y in b), "profitable exchange")
    clean = [sorted(i for i in c if i < n) for c in cells]
    require(clean == certificate["witness"]["bins"], "padding or membership mismatch")
    # Only the root layer, normalization, and this partition are needed. An
    # optimality proof for a different allocation must never transfer to it.
    job = dict(k=k, accuracy=record["job"]["accuracy"], gap=1,
               best=certificate["witness"], baselines={}, order=list(range(n)),
               nodes=0, actions=[], cuts=[], whole=record["job"]["whole"])
    return check(dict(record, job=job), expected, threads)["achieved_squared"]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("roots")
    ap.add_argument("allocation")
    ap.add_argument("--input", help="external exact polynomial")
    ap.add_argument("--threads", type=int)
    args = ap.parse_args()
    print(verify_exchange(read(args.roots), read(args.allocation),
                          read(args.input) if args.input is not None else None, args.threads))
