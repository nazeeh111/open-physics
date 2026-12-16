#!/usr/bin/env python3
"""Verify an equivariant distribution for every menu with five or six settings on one side."""

import json
import os
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
D = 10**12
SIX = [
    (1, 1, 0, 0, 0, 0),
    (1, 1, 1, 1, 0, 0),
    (1, 1, 1, 1, 1, 1),
    (2, 1, 1, 1, 1, 0),
    (2, 2, 1, 1, 1, 1),
    (3, 1, 1, 1, 1, 1),
    (3, 2, 2, 1, 1, 1),
]


def need(b):
    if not b:
        raise ValueError("invalid setting certificate")


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def ray_types(n):
    signs = [(1,) + b for b in product((1, -1), repeat=n - 1)]
    # All coordinates of a primitive extreme ray are at most 3.
    # Compute ranks of the zero sign lists by integer row additions.
    for h in combinations_with_replacement(range(4), n):
        if gcd(*h) != 1:
            continue
        basis = {}
        for b in signs:
            if dot(h, b):
                continue
            for i in range(n):
                x = b[i]
                if x and i in basis:
                    u = basis[i]
                    b = tuple(y * u[i] - x * z for y, z in zip(b, u))
                elif x:
                    basis[i] = b
                    break
        if len(basis) == n - 1:
            yield h[::-1]


def symmetry(n):
    edges = list(combinations(range(n), 2))
    moves = []
    for p in permutations(range(n)):
        m = [edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges]
        moves.append((p, m))
    return edges, moves


def polynomial(items, edges, moves):
    values = {(): D}
    for rep, val in items:
        need(
            1 <= len(rep) <= 5
            and all(type(i) is int and 0 <= i < len(edges) for i in rep)
        )
        need(type(val) is int)
        orbit = {tuple(sorted(M[i] for i in rep)) for _, M in moves}
        need(not set(values).intersection(orbit))
        values.update(dict.fromkeys(orbit, val))
    return values


def weights(u):
    # Sum |u.b| times the Walsh character of every subset of the six signs.
    count = 2 ** (len(u) - 1)
    if not any(u):
        return [count] * (2 * count)
    signs = [(1,) + b for b in product((1, -1), repeat=len(u) - 1)]
    values = [abs(dot(u, b)) for b in signs]
    out = []
    for mask in range(2 * count):
        s = 0
        for b, w in zip(signs, values):
            for j, v in enumerate(b):
                if mask >> j & 1:
                    w *= v
            s += w
        out.append(s)
    return out


def products(exe, blocks, use_t, n, order):
    text = [str(n), str(int(use_t)), str(len(blocks))]
    for k, d, cols, rows in blocks:
        need(len(cols) == len(rows))
        text.extend(map(str, (k, d, len(cols))))
        for i, (v, col) in enumerate(zip(rows, cols)):
            need(len(v) == i + 1)
            text.extend(map(str, v))
            text.append(str(len(col)))
            for j, x in col:
                text.extend(map(str, (j, x)))
    p = run([exe], input=" ".join(text), text=True, capture_output=True, check=True)
    for line in p.stdout.splitlines():
        bits, value = map(int, line.split())
        t = bits >> (3 * order)
        need(0 <= t <= 2)
        mon = tuple(i for i in range(order) for _ in range((bits >> (3 * i)) & 7))
        need(len(mon) + t <= 5)
        yield mon, t, value


def verify(values, entry, exe, edges, moves, threshold):
    coeff, r, blocks = entry
    a = tuple(coeff)
    size = 2 ** (len(a) - 1)
    top, bot = threshold
    need(all(type(x) is int for x in a))
    need(type(r) is int and 0 < r <= 6 and sum(a) <= 3 * r)
    B = [v for p, v in moves if tuple(a[j] for j in p) == a]
    price = weights(a)
    masks = [(1 << i) + (1 << j) for i, j in edges]
    flip = sum(1 << i for i, x in enumerate(a) if not x) if any(a) else 0

    @lru_cache(None)
    def mask(mon):
        x = 0
        for k in mon:
            x ^= masks[k]
        return x

    keys = {}

    def orbit(mon):
        if mon not in keys:
            terms = {tuple(sorted(p[i] for i in mon)) for p in B}
            keys.update(dict.fromkeys(terms, min(terms)))
        return keys[mon]

    error = {}

    def add(mon, t, c):
        if not c or mask(mon) & flip:
            return
        loc = orbit(mon), t
        error[loc] = error.get(loc, 0) + c

    # Common denominator bot*size*D^2*r^2.
    den = bot * size * D * D * r**2
    for mon, n in values.items():
        h = mask(mon)
        add(mon, 0, price[h] * n * bot * D * r**2)
        if any(a) and h == 0:
            add(mon, 1, -top * size * n * D * r**3)
    for mon, t, v in products(exe, blocks, any(a), len(a), len(edges)):
        c = -bot * size * v
        if t == 2:
            add(mon, 0, c * dot(a, a))
            for e, (i, j) in enumerate(edges):
                add(tuple(sorted(mon + (e,))), 0, c * 2 * a[i] * a[j])
        else:
            add(mon, t, c * r**2)
    flat = error.pop(((), 0), 0)
    margin = flat - sum((1 + 2 * t) * abs(c) for (_, t), c in error.items())
    print("row", a, "lower in units of 10^-8", margin * 10**8 // den, flush=True)
    need(margin * 10**6 > (22 if len(a) == 5 else 100) * den)


FIVE = [(1, 1, 0, 0, 0), (1, 1, 1, 1, 0), (2, 1, 1, 1, 1)]


def check(data, width, threshold, exe):
    rays = SIX if width == 6 else FIVE
    need(set(ray_types(width)) == set(rays))
    expected = [(0,) * width] + rays
    need([tuple(entry[0]) for entry in data["rows"]] == expected)
    edges, moves = symmetry(width)
    values = polynomial(data["coefficients"], edges, moves)
    print("Columns", width, "visibility", *threshold, flush=True)
    for row in data["rows"]:
        verify(values, row, exe, edges, moves, threshold)
    print("All rays certified.")


def build(exe):
    run(
        [
            os.getenv("CXX", "c++"),
            "-std=c++20",
            "-O3",
            ROOT / "products.cpp",
            "-o",
            exe,
        ],
        check=True,
    )


if __name__ == "__main__":
    with TemporaryDirectory(
        prefix="werner-settings-", ignore_cleanup_errors=True
    ) as tmp:
        exe = Path(tmp) / "products"
        build(exe)
        check(json.loads((ROOT / "five.json").read_bytes()), 5, (88, 125), exe)
        check(json.loads((ROOT / "six.json").read_bytes()), 6, (34601, 50000), exe)
