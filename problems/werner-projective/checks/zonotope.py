#!/usr/bin/env python3
"""Second verification of the five- and six-setting laws by integer minors and vector squares."""

import json
import os
import subprocess
from collections import defaultdict
from itertools import combinations, permutations, product
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
D = 10**12
ALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
AUX = 53


def require(ok):
    if not ok:
        raise ArithmeticError("column check failed")


def rays(width):
    # Fix one sign normal to all ones. Subtracting it from the others
    # leaves binary words of length width-1. Use each possible set
    # of width-2 distinct nonzero words and take signed maximal minors.
    m = width - 1
    words = list(product((0, 1), repeat=m))[1:]
    minors = {}
    for a, b in combinations(words, 2):
        minors[a, b] = {
            (i, j): a[i] * b[j] - a[j] * b[i] for i, j in combinations(range(m), 2)
        }
    schemes = []
    for h in range(m):
        keep = set(range(m)) - {h}
        options = []
        for i, j in combinations(sorted(keep), 2):
            z = tuple(sorted(keep - {i, j}))
            sign = (-1) ** (h + sum(int(i > x) + int(j > x) for x in z))
            options.append((sign, (i, j), z))
        schemes.append(options)
    found = set()
    for a, b, *rest in combinations(words, m - 1):
        x = minors[a, b]
        y = (
            minors[tuple(rest)]
            if len(rest) == 2
            else {(j,): u for j, u in enumerate(rest[0])}
        )
        u = [sum(s * x[i] * y[j] for s, i, j in scheme) for scheme in schemes]
        g = gcd(*u)
        if g:
            u.append(-sum(u))
            found.add(tuple(sorted([abs(v) // g for v in u], reverse=True)))
    return found


def matrix_terms(entries, width, pairs, edge):
    P = {1: D}
    for tup, n in entries:
        require(
            type(n) is int
            and 1 <= len(tup) <= 5
            and all(type(i) is int and 0 <= i < len(pairs) for i in tup)
        )
        pattern = [pairs[i] for i in tup]
        for v in permutations(range(width)):
            x = prod(edge[v[i], v[j]] for i, j in pattern)
            require(P.setdefault(x, n) == n)
    return P


def prefixes(k, d, actual, width, primes):
    labels = [1]
    if d:
        labels.extend(primes)
        if actual:
            labels.append(AUX)
    if d == 2:
        for i, p in enumerate(primes):
            labels.extend(p * q for q in primes[i:])
            if actual:
                labels.append(p * AUX)
    require(k + 2 * d <= 5)
    return [(v, *s) for s in product(range(width), repeat=k) for v in labels]


def squares(blocks, use_t, exe, width, primes, edge):
    require(0 < len(blocks) <= 1024)
    out = [
        str(width),
        " ".join(str(edge[i, j]) for i in range(width) for j in range(width)),
    ]
    tags = sorted({(entry[0], entry[1]) for entry in blocks})
    out.append(str(len(tags)))
    dims = []
    for k, d in tags:
        labels = prefixes(k, d, use_t, width, primes)
        out.append(f"{k} {len(labels)}")
        out.extend(" ".join(map(str, z)) for z in labels)
        dims.append(len(labels))
    out.append(str(sum(len(cols) for _, _, cols, _ in blocks)))
    for k, d, cols, low in blocks:
        group = tags.index((k, d))
        n = len(cols)
        require(len(low) == n and 1 <= n <= 240)
        for j, row in enumerate(low):
            require(len(row) == j + 1 and all(type(x) is int for x in row))
        for col in range(n):
            v = defaultdict(int)
            for j in range(col, n):
                for pos, x in cols[j]:
                    require(0 <= pos < dims[group] and type(x) is int)
                    v[pos] += x * low[j][col]
            values = [(i, a) for i, a in sorted(v.items()) if a]
            out.append(f"{group} {len(values)}")
            out.extend(f"{i} {a}" for i, a in values)
    p = subprocess.run(
        [exe], input="\n".join(out), text=True, capture_output=True, check=True
    )
    return [tuple(map(int, line.split())) for line in p.stdout.splitlines()]


def decode(m, primes):
    factors = []
    for p in (*primes, AUX):
        while m % p == 0:
            factors.append(p)
            m //= p
    require(m == 1)
    return factors


def evaluate(P, entry, exe, width, pairs, primes, edge, top, bot):
    a, r, blocks = entry
    actual = any(a)
    require(type(r) is int and r > 0)
    # Use the unnormalized length T, with a final scale bot*size*D^2*r^2.
    size = 2**width
    require(all(type(x) is int for x in a))
    rem = defaultdict(int)
    if actual:
        for bits in product((1, -1), repeat=width):
            s = abs(sum(x * y for x, y in zip(bits, a)))
            w = {1: 1}
            for m, n in sorted(P.items()):
                if m != 1:
                    h = next(k for k, p in enumerate(primes) if m % p == 0)
                    i, j = pairs[h]
                    w[m] = bits[i] * bits[j] * w[m // primes[h]]
                rem[m] += n * s * w[m] * bot * D * r * r
                rem[AUX * m] -= n * w[m] * top * D * r * r
    else:
        for m, n in P.items():
            rem[m] = n * size * bot * D * r * r
    for m, n in squares(blocks, actual, exe, width, primes, edge):
        if m % (AUX * AUX) == 0:
            for i, j in product(range(width), repeat=2):
                rem[(m // (AUX * AUX)) * edge[i, j]] -= bot * size * n * a[i] * a[j]
        elif m % AUX == 0:
            rem[m] -= bot * size * n * r
        else:
            rem[m] -= bot * size * n * r * r
    # Traverse the graph of monomials joined by swaps of equal coefficients.
    swaps = []
    for i, j in pairs:
        if a[i] == a[j]:
            v = list(range(width))
            v[i], v[j] = v[j], v[i]
            swaps.append(
                {AUX: AUX, **{p: edge[v[x], v[y]] for p, (x, y) in zip(primes, pairs)}}
            )
    possible = {m for m in rem if rem[m]} - {1}
    residual = 0
    while possible:
        m = possible.pop()
        factors = decode(m, primes)
        if actual and any(
            not a[i]
            and sum(factors.count(p) for p, e in zip(primes, pairs) if i in e) % 2
            for i in range(width)
        ):
            continue
        seen, pending = {m}, [m]
        while pending:
            val = pending.pop()
            parts = decode(val, primes)
            for h in swaps:
                key = prod(h[x] for x in parts)
                if key not in seen:
                    seen.add(key)
                    pending.append(key)
                    possible.discard(key)
        residual += abs(sum(rem[u] for u in seen)) * (sum(a) if m % AUX == 0 else 1)
    lower = rem[1] - residual
    print(
        "ray",
        a,
        "lower in units of 10^-8",
        lower * 10**8 // (bot * size * D**2 * r**2),
        flush=True,
    )
    require(lower * 10**6 > (22 if width == 5 else 100) * bot * size * D**2 * r**2)


def test(data, width, top, bot, exe):
    need = rays(width)
    require(len(need) == (7 if width == 6 else 3))
    need.add((0,) * width)
    require(need == {tuple(a) for a, _, _ in data["rows"]})
    pairs = list(combinations(range(width), 2))
    primes = ALL[: len(pairs)]
    edge = {(i, j): p for (i, j), p in zip(pairs, primes)}
    edge.update({(j, i): edge[i, j] for (i, j) in pairs})
    edge.update({(i, i): 1 for i in range(width)})
    P = matrix_terms(data["coefficients"], width, pairs, edge)
    print("Width", width, "at", top, "/", bot, flush=True)
    for row in data["rows"]:
        evaluate(P, row, exe, width, pairs, primes, edge, top, bot)
    print("Independent tensor comparison passed.")


def build(exe):
    subprocess.run(
        [
            os.getenv("CXX", "c++"),
            "-O3",
            "-std=c++20",
            ROOT / "vector_squares.cpp",
            "-o",
            exe,
        ],
        check=True,
    )


if __name__ == "__main__":
    with TemporaryDirectory(
        prefix="werner-zonotope-", ignore_cleanup_errors=True
    ) as tmp:
        exe = Path(tmp) / "squares"
        build(exe)
        test(json.loads((ROOT / "five.json").read_bytes()), 5, 88, 125, exe)
        test(json.loads((ROOT / "six.json").read_bytes()), 6, 34601, 50000, exe)
