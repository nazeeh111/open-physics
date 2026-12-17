#!/usr/bin/env python3
"""Exact verification for the cyclic three-row inequality. Python 3.10+.

Uses exact integer arithmetic on Bernstein coefficients and principal minors.
"""
from gzip import decompress
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIGEST = "c7755b1e103dfba56ae527b03e52b5fdc8b5d9ce86784575f29d40a6bedc447f"
DOMAIN = [20, 39, 100]
MARGIN_DEN = 40000
N = 72
SIDE = range(2)
I = range(3)
J = range(6)
ZERO = (0, 0, 0)


def require(x, msg):
    if not x:
        raise ValueError(msg)


def combine(a, b, k=1):
    return tuple(x + k*y for x, y in zip(a, b, strict=True))


def rho(a):
    return a % 3 + a // 3


def deg(u):
    a, b = divmod(u, 6)
    return (rho(b)-rho(a)) % 3


def adj(u):
    return 6*(u % 6)+u//6


def reflect(u):
    def r(i):
        return (-i) % 3 + 3*(1-i//3)
    return 6*r(u//6)+r(u % 6)


def h(u, v):
    if deg(u) != deg(v):
        return None
    return min(tuple(sorted((x, y))) for x, y in (
        (u, v), (adj(u), adj(v)), (reflect(u), reflect(v)),
        (adj(reflect(u)), adj(reflect(v)))))


def m(u, i, j, v):
    if (deg(u)+i-deg(v)-j-1) % 3:
        return None
    return min((u, i, j, v), (reflect(v), (-j) % 3, (-i) % 3, reflect(u)))


def indices(q):
    v = [(p, i, u) for p, i, u in product(SIDE, I, range(36))
         if (deg(u)+i+p) % 3 == q]
    require(len(v) == N, "block size")
    return v


def gram(a, b):
    p, i, u = a
    r, j, v = b
    if p == r:
        return h(u, v) if i == j else None
    return m(u, i, j, v) if p == 0 else m(v, j, i, u)


def relation(tag):
    letter, *data = tag
    require(all(type(x) is int for x in data), "integer relation index")
    if letter in ("H", "M"):
        a, b, *ij = data
        require(a in J and b in J, "index in signed sum")
        if letter == "H":
            require(not ij, "H arity")
            for k in J:
                yield h(6*k+a, 6*k+b), 1-2*(k//3)
        else:
            i, j = ij
            require(i in I and j in I, "unitary block")
            for k in J:
                yield m(6*b+k, i, j, 6*a+k), 1-2*(k//3)
        return
    u, i, k = data
    require(0 <= u < 36 and i in I and k in J, "row index")
    if letter == "L":
        for j in I:
            yield m(u, i, j, 6*(3+j)+k), 1
        yield h(u, 6*i+k), -1
    else:
        require(letter == "R", "unknown relation")
        for j in I:
            yield m(6*j+k, j, i, u), 1
        yield h(6*(3+i)+k, u), -1


def target(scale):
    # t times the claimed deficit. Bernstein basis on [l/d, r/d].
    l, r, d = DOMAIN
    require(scale % (8*d*d) == 0, "scale divisibility")
    cross = (4*l, 2*(l+r), 4*r)
    norm = tuple(4*d*d-d*(a+b)-2*a*b for a, b in [(l, l), (l, r), (r, r)])
    for i, j in product(I, repeat=2):
        x, y = 6*i+j, 6*(3+i)+3+j
        yield h(x, x), (1, 1, 1), 2*scale
        yield h(y, y), (1, 1, 1), 2*scale
        yield h(x, y), cross, -scale//d
    for j in I:
        for a, b in product((j, 21+j, 9+j, 30+j), repeat=2):
            yield h(a, b), norm, -scale//(8*d*d)


def lifts(q):
    # Each entry is 0, 1 or t, specified by the nonzero degree 0 or 1.
    out = {}
    for i, (p, j, u) in enumerate(indices(q)):
        if deg(u):
            continue
        a, b = divmod(u, 6)
        e = int((a, b) == (2, 4)) - int((a, b) == (4, 2)) + int(p == j == 1)
        out.setdefault(e, {})[i] = int(rho(a) % 3 == 2)
    return list(out.values())


def definite(A):
    # Sylvester's criterion using the integer leading principal minors.
    prev = 1
    for k in range(N):
        p = A[k][k]
        require(p > 0, "nonpositive leading principal minor")
        for i in range(k+1, N):
            for j in range(k+1, i+1):
                v, r = divmod(p*A[i][j]-A[i][k]*A[j][k], prev)
                require(r == 0, "inexact Bareiss division")
                A[i][j] = v
        prev = p
    return prev


def positive(q, A, scale):
    # D(t) annihilates the listed vectors. After a positive update along
    # those vectors and a diagonal debit, check all three matrix coefficients.
    from math import gcd
    l, r, d = DOMAIN
    V = lifts(q)
    require(len(V) == (3, 3, 4)[q], "support count")
    mul = 50*d*d*MARGIN_DEN
    B = [[[c[k]*mul for c in row] for row in A] for k in I]
    for v in V:
        w = {i: (l, r) if e else (d, d) for i, e in v.items()}
        for row in A:
            z = [0]*4
            for j, (u, v1) in w.items():
                a, b, c = row[j]
                z[0] += a*u
                z[1] += a*v1+2*b*u
                z[2] += 2*b*v1+c*u
                z[3] += c*v1
            require(not any(z), "cubic null relation")
        for i, j in product(w, repeat=2):
            a, b = w[i]
            c, e = w[j]
            for k, val in enumerate((2*a*c, a*e+b*c, 2*b*e)):
                B[k][i][j] += scale*4*MARGIN_DEN*val
    bits = []
    for matrix in B:
        for i in range(N):
            matrix[i][i] -= scale*(mul//MARGIN_DEN)
        g = gcd(*(a for row in matrix for a in row))
        require(g > 0, "zero matrix")
        det = definite([[a//g for a in row] for row in matrix])
        bits.append(det.bit_length())
    print("Charge", q, "nullity", len(V), "positive pivots", 3*N,
          "determinant bits", *bits, flush=True)


def polynomial(c):
    require(len(c) == 3 and all(type(x) is int for x in c), "polynomial")
    return tuple(c)


def verify(data):
    scale = data["scale"]
    require(type(scale) is int and scale > 0, "scale")
    require(data["domain"] == DOMAIN, "parameter range")
    ledger = {}

    def add(k, c, a):
        if k is not None:
            ledger[k] = combine(ledger.get(k, ZERO), c, a)

    require(len(data["lower"]) == 3, "block count")
    for q, lower in enumerate(data["lower"]):
        idx = indices(q)
        A = [[ZERO for _ in idx] for _ in idx]
        for i, j, c in lower:
            require(type(i) is int and type(j) is int and 0 <= j <= i < N, "triangle")
            require(A[i][j] == ZERO, "repeated position")
            A[i][j] = A[j][i] = polynomial(c)
        for i, j in product(range(N), repeat=2):
            add(gram(idx[i], idx[j]), A[i][j], 1)
        positive(q, A, scale)
    for tag, c in data["relations"]:
        for k, sign in relation(tag):
            add(k, polynomial(c), sign)
    for k, c, a in target(scale):
        add(k, c, -a)
    require(all(z == ZERO for z in ledger.values()), "coefficient mismatch")
    print("All", len(ledger), "moment coefficients match, including",
          len(data["relations"]), "signed identities.")


def main():
    blob = decompress((HERE / "cyclic.json.gz").read_bytes())
    require(sha256(blob).hexdigest() == DIGEST, "uncompressed digest")
    verify(json.loads(blob))


if __name__ == "__main__":
    main()
