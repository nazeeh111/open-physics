#!/usr/bin/env python3
"""Separate verifier for the two centered-moment certificates.

Use generator closure, a common integer denominator and exact
orthogonal projection. Altering either probability shift or slice
order must fail to reproduce the inequality.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, lcm
from pathlib import Path
import gzip
import json

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

F = Fraction
group = range(4)
bits = (0, 1)
outcomes = list(product(group, (1, -1)))
traces = list(product(bits, outcomes, group, group))
order = {w: i for i, w in enumerate(traces)}
ref = [order[1, a, 3, 3] for a in outcomes]
degrees = [(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (2, 0)]


def character(x, y):
    return (-1)**((x >> 1)*(y & 1) + (y >> 1)*(x & 1))


def maps(p, b, i, j):
    k, sign = b
    yield p, (k, -sign), i, j
    yield p ^ 1, b, i, j
    if p:
        yield p, (k ^ 1, sign), i, j
    else:
        yield p, (k, character(1, k)*sign), i ^ 1, j ^ 1
    for g in [(0, 1, 3, 2), (0, 3, 2, 1)]:
        yield p, (g[k], sign), g[i], g[j]
    yield p, b, j, i


def orbit_table():
    edits = list(zip(*([order[a] for a in maps(*r)] for r in traces)))
    adj = edits.pop()
    entry = {e: [[-1]*256 for i in traces] for e in degrees}
    n = 0
    for e in reversed(degrees):
        for i in range(256):
            for j in range(i, 256):
                if entry[e][i][j] != -1:
                    continue
                todo = [(e, i, j)]
                while todo:
                    a, x, y = todo.pop()
                    if entry[a][x][y] >= 0:
                        assert entry[a][x][y] == n
                        continue
                    entry[a][x][y] = entry[a][y][x] = n
                    todo.extend((a, perm[x], perm[y]) for perm in edits)
                    todo.append((a[::-1], adj[x], adj[y]))
                n += 1
    assert n == 436
    return entry, n


M, nvars = orbit_table()


def normal_basis(centered):
    # Differences between identity tests with the same total degree.
    eqs = set()
    for d in range(3):
        for x in range(256):
            u = Counter(M[d, 0][x][y] for y in ref)
            for p, i, e in product(bits, group, range(d+1)):
                v = Counter(M[e, d-e][x][order[p, a, i, i]] for a in outcomes)
                v.subtract(u)
                eqs.add(tuple(sorted((k, c) for k, c in v.items() if c)))
    if centered:
        u = Counter(M[1, 0][x][y] for x, y in product(ref, repeat=2))
        eqs.add(tuple(sorted(u.items())))

    basis = []
    for eq in sorted(eqs):
        w = [0]*nvars
        for k, c in eq:
            w[k] = c
        for v, norm2 in basis:
            d = sum(x*y for x, y in zip(w, v))
            if d:
                w = [x*norm2 - y*d for x, y in zip(w, v)]
                r = gcd(*w)
                if not r:
                    break
                w = [x//r for x in w]
        if any(w):
            assert all(not sum(x*y for x, y in zip(w, v)) for v, _ in basis)
            basis.append((w, sum(x*x for x in w)))
    assert len(basis) == 32 + int(centered)
    return basis


def triangle(rows, n):
    # Outer products of the rows. Use only the nonzero columns.
    assert rows and all(len(r) == n and all(type(t) is int for t in r) for r in rows)
    accum = {}
    for r in rows:
        active = [(a, t) for a, t in enumerate(r) if t]
        for i, t in active:
            col = accum.setdefault(i, [0]*(i+1))
            for j, u in active:
                if j > i:
                    break
                col[j] += t*u
    for i, col in accum.items():
        for j, c in enumerate(col):
            if c:
                yield i, j, c if i == j else 2*c


def test(file, s, h, eta, beta):
    with gzip.open(Path(__file__).with_name(file+".json.gz")) as stream:
        doc = json.load(stream)
    assert tuple(map(F, (doc[k] for k in ("s", "h", "eta", "center")))) == (s, h, eta, beta)
    factors = doc["factors"]
    scale = doc["scale"]
    assert scale == 10**14
    gamma8 = 1/(2*(s-1))
    delta16 = 1/(2*(s*s-1))
    den = h.denominator**2*lcm(beta.denominator, gamma8.denominator,
                              delta16.denominator, 4, scale**2, eta.denominator)
    c = [0]*nvars
    shift = Counter()

    def integer(x):
        assert x.denominator == 1
        return x.numerator

    # The 32 equal contributions for each sign permit using a single
    # representative in the score. Shift the column for a negative control.
    for d, e in product(bits, repeat=2):
        base = den*h**(d+e)
        ind = M[d, e]
        for x, y in product(ref, repeat=2):
            c[ind[x][y]] -= integer(base*beta)
            if d == e == 1:
                c[ind[x][y]] -= integer(base*eta)
        for sign in [-1, 1]:
            def term(i, j, k, l):
                return ind[order[0, (0, 1), i, k]][order[1, (0, sign), j, l]]
            for i, j in product(group, repeat=2):
                c[term(i, j, i, j)] += integer(8*base)*sign*character(i, j)
            if sign < 0:
                continue
            for p in bits:
                col = Counter((i, p) for i in group)
                row = Counter((0, j) for j in group)
                diff = col.copy()
                diff.subtract(row)
                for v, weight in [(col, gamma8), (row, gamma8), (diff, -delta16)]:
                    for (i, j), (k, l) in product(v, repeat=2):
                        a = term(i, j, k, l)
                        t = integer(32*base*weight)*v[i, j]*v[k, l]
                        if not p:
                            c[a] += t
                        shift[a] += t if p else -t

    mul = den//scale**2
    for i, j, t in triangle(factors.pop("g"), 768):
        u, x = divmod(i, 256)
        v, y = divmod(j, 256)
        exponent = (int(u == 2) + int(v == 2), int(u == 1) + int(v == 1))
        c[M[exponent][x][y]] += t*mul

    if eta:
        polys = {"prod": (1, h, h, h*h), "left": (1, 0, h, 0)}
    else:
        polys = {"gp-1,1": (1, 1, -1, -1), "gp1,1": (1, 1, 1, 1),
                 "gp-1,-1": (1, -1, -1, 1)}
        for x, y, t in triangle(factors.pop("g2"), 256):
            c[M[0, 0][x][y]] += mul*t
            c[M[2, 0][x][y]] -= mul*t
    for key, poly in polys.items():
        terms = [(M[a], integer(mul*b)) for a, b in zip(product(bits, repeat=2), poly) if b]
        for i, j, t in triangle(factors.pop(key), 256):
            for table, w in terms:
                c[table[i][j]] += t*w

    for key in list(factors):
        if key.startswith("v"):
            p, k, sign = map(int, key[1:].split(","))
            for i, j, t in triangle(factors.pop(key), 32):
                a, b = divmod(i % 16, 4)
                u, v = divmod(j % 16, 4)
                x, y = order[0, (0, 1), a, u], order[p, (k, sign), b, v]
                c[M[i//16, j//16][x][y]] += t*mul

    swap = Counter()
    for key, dim in [("sl", 64)] + ([] if eta else [("sg", 32)]):
        for i, j, t in triangle(factors.pop(key), dim):
            r, a = divmod(i % 32, 4)
            u, b = divmod(j % 32, 4)
            for reverse in bits:
                def label(l):
                    return outcomes[l] if reverse else (l % 4, (-1)**(l//4))
                x, y = order[0, label(r), 0, a], order[0, label(u), 0, b]
                terms = [(0, 1), (2, -1)] if key == "sg" else [(i//32 + j//32, 1)]
                for degree, g in terms:
                    m = M[0, degree]
                    def add(k, coeff):
                        if not reverse:
                            c[k] += coeff
                        swap[k] += coeff if reverse else -coeff
                    add(m[x][y], -g*t*mul)
                    if r == u:
                        for z in ref:
                            add(m[z][order[0, label(r), a, b]], g*t*mul)
    assert not factors
    basis = normal_basis(bool(eta))

    def residual(perturbation):
        src = [a + perturbation[i] for i, a in enumerate(c)]
        v = src.copy()
        for w, norm2 in basis:
            d = F(sum(x*y for x, y in zip(src, w)), norm2)
            if d:
                for j, x in enumerate(w):
                    if x:
                        v[j] -= d*x
        assert all(sum(x*y for x, y in zip(w, v)) == 0 for w, _ in basis)
        return sum(map(abs, v))/den

    r = residual(Counter())
    radius = max(F(1), 1/h**2 if eta else 1/(1-h)**2)
    room = s-beta-eta*F(4, 625)
    print(file, "projected residual", r, "cost", r*radius, flush=True)
    limit = F("5.193158") if eta else F("5.197017")
    assert beta + r*radius < limit < s-eta*F(4, 625)
    assert r*radius < room
    for wrong in (shift, swap):
        assert residual(wrong)*radius > room
    print("Wrong column and slice order each rejected.")


if __name__ == "__main__":
    test("window", F(64963, 12500), F(5, 29), F(0), F("5.19701641"))
    test("dispersion", F("5.197"), F(1, 6), F(3, 5), F("5.19315689"))
