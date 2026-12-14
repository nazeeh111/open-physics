#!/usr/bin/env python3
"""Rational coefficient checks for centered Schmidt moments.

Run with ordinary Python from any directory. The earlier schmidt.py
supplies the label actions, not any bound or any numerical input.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise SystemExit("Use Python without -O.")

here = Path(__file__).resolve().parent
old = run_path(str(here/"schmidt.py"))
decode, address, chi, diag = (old[k] for k in ("decode", "address", "chi", "diagonal"))
G, labels = old["G"], old["labels"]
base = diag(0, 0)


@lru_cache(None)
def index(d, e):
    """Orbits of the (d,e) weighted Gram before normalization."""
    assert 0 <= d and 0 <= e and d + e <= 2
    if d > e:
        adj = [address(p, k, t, j, i) for p, k, t, i, j in map(decode, range(256))]
        m = index(e, d)
        return [[m[i][j] for j in adj] for i in adj]
    shift = {(0, 0): 0, (0, 1): 90, (0, 2): 218, (1, 1): 346}
    r = shift[d, e] - (0 if d == e else 90)
    return [[t+r for t in row] for row in old["orbits"](d == e)]


def mass(d):
    m = index(0, d)
    return Counter(m[i][j] for i, j in product(base, repeat=2))


@lru_cache(None)
def equations(centered):
    """Sum of a diagonal family equals the identity at each setting."""
    pivots = {}

    def add(row):
        w = {i: F(t) for i, t in row.items() if t}
        while w:
            j = min(w)
            v = w[j]
            if j not in pivots:
                pivots[j] = {i: t/v for i, t in w.items()}
                return
            for i, t in pivots[j].items():
                u = w.get(i, 0) - v*t
                if u:
                    w[i] = u
                else:
                    del w[i]

    for n in range(3):
        for d, p, i, j in product(range(n+1), range(2), G, range(256)):
            w = Counter(index(d, n-d)[k][j] for k in diag(p, i))
            w.subtract(index(0, n)[k][j] for k in base)
            add(w)
    if centered:
        add(mass(1))
    assert len(pivots) == 32 + int(centered)
    return pivots


def objective(s, h, eta, beta):
    """Expand all 64 output pairs, including the difference penalty."""
    gamma, delta = 4/(s-1), 8/(s*s-1)
    c = Counter()
    for d, e in product(range(2), repeat=2):
        m = index(d, e)
        rho = h**(d+e)
        for i, j in product(base, repeat=2):
            c[m[i][j]] -= rho*beta
        for (k, t), (l, u) in product(labels, repeat=2):
            q = t*u*chi(k, l)

            def at(i, j, a, b):
                return m[address(0, k, t, i, a)][address(1, l, u, j, b)]

            for i, j in product(G, repeat=2):
                c[at(i, j, i, j)] += rho*q*chi(i ^ l, j ^ k)/4
                if q == 1:
                    c[at(i, k, j, k)] += rho*(2*gamma-delta)/16
                    c[at(l, i, l, j)] += rho*(2*gamma-delta)/16
                    c[at(i, k, l, j)] += rho*delta/8
    for i, t in mass(2).items():
        c[i] -= eta*h*h*t
    return c


def blocks(factors, h, centered):
    out = Counter()

    def gram(name, n):
        return old["square"](factors.pop(name), n)

    def full(matrix, d, e, weight=1, r=0, c=0):
        m = index(d, e)
        subtotal = Counter()
        for i in range(256):
            for j, x in enumerate(matrix[256*r+i][256*c:256*c+256]):
                if x:
                    subtotal[m[i][j]] += x
        for j, x in subtotal.items():
            out[j] += weight*x

    # The monomials in the large block are 1, z_q, z_p.
    monomials = [(0, 0), (0, 1), (1, 0)]
    M = gram("g", 768)
    for r, (d, e) in enumerate(monomials):
        for c, (a, b) in enumerate(monomials):
            full(M, d+a, e+b, 1, r, c)
    if centered:
        for name, u, v in [("left", h, 0), ("prod", h, h)]:
            M = gram(name, 256)
            full(M, 0, 0)
            full(M, 1, 0, u)
            if v:
                full(M, 0, 1, v)
                full(M, 1, 1, u*v)
    else:
        M = gram("g2", 256)
        full(M, 0, 0)
        full(M, 2, 0, -1)
        for u, v in [(1, 1), (-1, -1), (-1, 1)]:
            M = gram(f"gp{u},{v}", 256)
            full(M, 0, 0)
            full(M, 1, 0, u)
            full(M, 0, 1, v)
            full(M, 1, 1, u*v)

    for p, k, t in [(0, 0, 1), (0, 0, -1), (0, 1, 1), (1, 0, 1), (1, 0, -1)]:
        M = gram(f"v{p},{k},{t}", 32)
        for d, e, i, j, a, b in product(range(2), range(2), G, G, G, G):
            r, c = address(0, 0, 1, i, a), address(p, k, t, j, b)
            out[index(d, e)[r][c]] += M[16*d+4*i+j][16*e+4*a+b]

    def add_slice(M, n, u, v, sign):
        m = index(0, n)
        for a, b, i, j in product(range(8), range(8), G, G):
            r, t = a % 4, (-1)**(a//4)
            k, w = b % 4, (-1)**(b//4)
            h0 = M[32*u+4*a+i][32*v+4*b+j]*sign
            x, y = address(0, r, t, 0, i), address(0, k, w, 0, j)
            out[m[x][y]] -= h0
            if a == b:
                z = address(0, r, t, i, j)
                for l in base:
                    out[m[l][z]] += h0

    M = gram("sl", 64)
    for u, v in product(range(2), repeat=2):
        add_slice(M, u+v, u, v, 1)
    if not centered:
        M = gram("sg", 32)
        add_slice(M, 0, 0, 0, 1)
        add_slice(M, 2, 0, 0, -1)
    assert not factors
    return out


def verify(blob):
    d = json.loads(gzip.decompress(blob))
    s, h, eta, beta = (F(d.pop(k)) for k in ("s", "h", "eta", "center"))
    scale = d.pop("scale")
    assert scale == 10**14 and 5 < s < 6 and 0 < h < 1 and eta >= 0
    centered = bool(eta)
    c = objective(s, h, eta, beta)
    for i, x in blocks(d.pop("factors"), h, centered).items():
        c[i] += F(x)/scale**2
    assert not d
    for i, eq in sorted(equations(centered).items()):
        v = c[i]
        for j, x in eq.items():
            c[j] -= v*x
        assert c[i] == 0
    radius = 1/h**2 if centered else 1/(1-h)**2
    err = sum(map(abs, c.values()))
    cap = beta + radius*err
    print("s", s, "h", h, "eta", eta, "center", beta)
    print("residual", err, "score bound before dispersion term", cap)
    assert cap + eta*F(4, 625) < s
    assert s**3 - 2*s**2 - 17*s + 2 < 0
    return s, h, eta, beta, err, cap


CASES = {
    "dispersion": (
        "35cbe09980831036c2d083a0fcbe68a718ca7afbd18c935036ec67468e7a732b",
        F("5.197"), F(1, 6), F(3, 5), F("5.19315689"), F("0.0000000045"),
        F("5.193158")),
    "window": (
        "a0ed9827e3a03519f9682a27e89346f0b552bf66e45085fbc7a8652d968fdb06",
        F("5.19704"), F(5, 29), F(0), F("5.19701641"), F("0.00000011"),
        F("5.197017")),
}


def main():
    if len(sys.argv) > 1:
        for arg in sys.argv[1:]:
            verify(Path(arg).read_bytes())
        return
    for name, (digest, s, h, eta, beta, tolerance, bound) in CASES.items():
        blob = (here/(name+".json.gz")).read_bytes()
        assert sha256(blob).hexdigest() == digest
        a, b, d, f, err, value = verify(blob)
        assert (a, b, d, f) == (s, h, eta, beta)
        assert err < tolerance and value < bound and bound + eta*F(4, 625) < s
    print("Both centered moment inequalities verified.")


if __name__ == "__main__":
    main()
