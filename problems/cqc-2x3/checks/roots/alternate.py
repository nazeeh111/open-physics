#!/usr/bin/env python3
"""Independent exact test using monomial matrices and characteristic polynomials.

Uses just the two JSON files. The production verifier in the source archive
uses a Weyl multiplication rule and Schur complements instead.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import lcm
from pathlib import Path
import json


def check(test, name):
    if not test:
        raise ValueError(name)


def positive(g):
    # Coefficients of det(x I + g), by the Faddeev--LeVerrier recurrence.
    # A real symmetric matrix has real spectrum. Nonnegative coefficients
    # exclude all positive roots of this polynomial.
    n = len(g)
    h = [[int(i == j) for j in range(n)] for i in range(n)]
    rank = 0
    for k in range(1, n+1):
        # h is a polynomial in g, hence symmetric.
        b = [[sum(x*y for x, y in zip(r, s)) for s in h] for r in g]
        coeff, rem = divmod(sum(b[i][i] for i in range(n)), k)
        check(rem == 0 and coeff >= 0, "characteristic coefficient")
        if coeff:
            rank = k
        h = [[(coeff if i == j else 0) - t for j, t in enumerate(r)]
             for i, r in enumerate(b)]
        if not any(any(r) for r in h):
            break
    check(not any(any(r) for r in h), "Cayley-Hamilton")
    return rank


points = list(product(range(3), repeat=2))
cols = [(0, 1), (0, 2), (1, 0), (2, 0)]


def inv(w):
    return (-w[0]) % 3, (-w[1]) % 3


def wt(*w):
    return tuple(sum(s) % 3 for s in zip(*w))


@lru_cache(None)
def trace(*seq):
    # Apply the monomial matrices to each of the three coordinate vectors.
    # The two integer coefficients represent u + v omega.
    u, v = 0, 0
    for j in range(3):
        x, a = j, 0
        for r, s in reversed(seq):
            a += 2*r*s + s*x
            x = (x+r) % 3
        if x == j:
            i, k = ((1, 0), (0, 1), (-1, -1))[a % 3]
            u += i
            v += k
    return u, v


def real2(a, b):
    # 2 Re (ab), in the basis 1, omega.
    u, v = a
    s, t = b
    return 2*u*s - u*t - v*s - v*t


def direct():
    result = {}
    for u, v in product(cols, repeat=2):
        b = inv(u)
        for p, q, s in product(points, repeat=3):
            t = inv(wt(b, v, p, q, s))
            k = u, v, tuple(sorted((p, q, s, t)))
            z = result.setdefault(k, [0, 0, 0])
            n = trace(p, q)
            z[0] += real2(n, trace(s, t, b, v)) + real2(n, trace(s, t, v, b))
            z[1] += 2*real2(n, trace(s, b, t, v))
            z[2] += 2*real2(trace(p, q, b), trace(s, t, v))
    return result


def read_blocks(filename):
    raw = json.loads(Path(__file__).with_name(filename).read_text())
    sizes = [40]*3 + [20]*3 if filename == "angular.json" else [20]*8
    data = []
    ranks = []
    for n, blob in zip(sizes, raw, strict=True):
        d, *rows = blob
        check(type(d) is int and d > 0, "denominator")
        check([len(r) for r in rows] == list(range(n, 0, -1)), "shape")
        g = [[rows[min(i, j)][abs(i-j)] for j in range(n)] for i in range(n)]
        check(all(type(x) is int for r in g for x in r), "integer")
        ranks.append(positive(g))
        data.append((d, g))
    print(filename, "characteristic polynomials verified, ranks", *ranks, flush=True)
    return data


def permutations(angular):
    for p, q in product([1, 2], repeat=2):
        for transpose in range(1+int(angular)):
            f = {(a, b): (p*a % 3, q*b % 3)[::1-2*transpose] for a, b in points}
            yield f


def compare(direct_terms, angular, data):
    # Iterate destination sectors and average only over maps to that sector.
    out = Counter()
    scale = 8*lcm(*(d for d, g in data))
    reps = [(0, 0), (0, 1), (1, 1)] if angular else [(0, 0), (0, 1), (1, 0), (1, 1)]
    for i, (d, g) in enumerate(data):
        j, r = divmod(i, len(reps))
        src = reps[r]
        basis = [(a, b, u) for a, b in combinations_with_replacement(points, 2)
                 for u in cols if wt(a, b, u) == src]
        for dest in points:
            perms = [f for f in permutations(angular) if f[src] == dest]
            for f in perms:
                k, rem = divmod(scale, d*len(perms))
                check(not rem, "integer scale")
                for l, row in enumerate(g):
                    a, b, x = basis[l % 20]
                    for h, entry in enumerate(row):
                        if not entry:
                            continue
                        p, q, y = basis[h % 20]
                        u, v = f[x], f[y]
                        same = (u[0] == 0) == (v[0] == 0)
                        deg = j+l//20+h//20 if angular else (j if same else 0)
                        key = u, v, tuple(sorted([inv(f[a]), inv(f[b]), f[p], f[q]]))
                        out[deg, key] += entry*k
    for key, (A, B, C) in direct_terms.items():
        u, v, _ = key
        # A, B, C equal 4 times the real trace coefficients in the paper.
        if (u[0] == 0) == (v[0] == 0):
            rhs = (5*A+4*B-9*C, 8*A-5*B-3*C, 3*(A-B)) if angular else (
                (8 if u[0] == 0 else 24)*(A-C), 9*(A-B))
        elif angular:
            rhs = (9*C - 4*A - 5*B,)*2
        else:
            rhs = (15*A+9*B-24*C,)
        for z, val in enumerate(rhs):
            check(4*out.pop((z, key), 0) == scale*val, "trace polynomial")
    check(not any(out.values()), "unexpected terms")


if __name__ == "__main__":
    terms = direct()
    compare(terms, True, read_blocks("angular.json"))
    compare(terms, False, read_blocks("coupled.json"))
    print("Both polynomial comparisons passed.")
