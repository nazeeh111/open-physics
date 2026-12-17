#!/usr/bin/env python3
"""Second check of the three-row comparison (standard Python 3.10+).

Use oriented matrix words before symmetry reduction. Check quadratic
polynomials on three arguments and cubic ones on four. For each positivity
test eliminate in reverse order and round down in the matrix order.
"""
from collections import defaultdict
import gzip
import json
from pathlib import Path

O = (0, 0, 0)
PARAM = (0, 1, 2)


def check(ok, what):
    if not ok:
        raise ValueError(what)


def evaluate(w, k):
    a, b, c = w
    return (1-k)**2*a+2*k*(1-k)*b+k*k*c


def scale(k, x):
    return tuple(k*i for i in x)


def add(x, y):
    return tuple(u+v for u, v in zip(x, y, strict=True))


def strict(A):
    # If the lower-right pivot v is positive, the actual Schur complement
    # equals this integer update plus n*I minus a symmetric matrix with
    # all entries in [0,1), where n is the remaining order.
    for k in range(len(A)-1, -1, -1):
        v = A[k][k]
        check(v > 0, "nonpositive pivot")
        for i in range(k):
            for j in range(i+1):
                A[i][j] -= (A[k][i]*A[k][j])//v
            A[i][i] -= k


def wires(q):
    out = []
    for l in range(6):
        u = l % 3 + l//3
        for a in range(6):
            for b in range(6):
                c = [0, 1, 2, 1, 2, 0]
                if (u-c[a]+c[b]-q) % 3 == 0:
                    out.append((l, a, b))
    check(len(out) == 72, "row count")
    return out


def check_matrix(M, q, scale0):
    # List the nonzero blocks at the equality example, as multiples
    # of powers of the auxiliary unitary. The last two have weights t.
    big = {(i, j) for p in [(0, 5), (1, 3)] for i in p for j in p}
    little = {(2, 2): 0, (4, 4): 0, (2, 4): 1, (4, 2): -1}
    shifts = defaultdict(dict)
    for k, (l, a, b) in enumerate(wires(q)):
        if (a, b) in big:
            shifts[int(l == 4)][k] = 0
        if (a, b) in little:
            shifts[int(l == 4)+little[a, b]][k] = 1
    # Recover each updated matrix coefficient from three integer values.
    mats = []
    for k in range(4):
        t = 20+19*k  # 100 times the parameter
        D = [[evaluate(v, k) for v in row] for row in M]
        for index in shifts.values():
            col = {i: (t if d else 100) for i, d in index.items()}
            for row in D:
                check(sum(row[i]*d for i, d in col.items()) == 0, "kernel")
        if k == 3:
            continue
        for i in range(72):
            for j in range(72):
                D[i][j] *= 1000000
            D[i][i] -= 25*scale0
        for index in shifts.values():
            col = {i: (t if d else 100) for i, d in index.items()}
            for i, a in col.items():
                for j, b in col.items():
                    D[i][j] += 16*a*b*scale0
        mats.append(D)
    # For p(u)=(1-u)^2 L+2u(1-u) M+u^2 R, p(0)+4p(1)-p(2)=4M.
    L, R, Y = mats
    mid = [[L[i][j]+4*R[i][j]-Y[i][j] for j in range(72)] for i in range(72)]
    for B in (L, R, mid):
        strict(B)
    print("Charge", q, "kernel vectors", len(shifts), "lower pivots", 3*len(L), flush=True)


def star(z):
    r, i, j = z
    return (-r, j, i)


def sym(z):
    r, i, j = z
    inv = [3, 5, 4, 0, 2, 1]
    return (0, inv[i], inv[j]) if not r else (-r, (-i) % 3, (-j) % 3)


def real_trace(w):
    a = tuple(w)
    b = tuple(star(t) for t in a[::-1])
    return min(z[k:]+z[:k] for z in (a, b) for k in range(len(z)))


def trace_check(data, matrices):
    result = defaultdict(lambda: O)

    def pay(c, *word):
        for w in (word, tuple(map(sym, word))):
            k = real_trace(w)
            result[k] = add(result[k], c)

    def block(u):
        return (0, u//6, u % 6)

    for q, M in enumerate(matrices):
        idx = wires(q)
        for r, (i, a, b) in enumerate(idx):
            for s, (j, c, d) in enumerate(idx):
                g = tuple(evaluate(M[r][s], k) for k in PARAM)
                if i < 3 <= j:
                    pay(g, (0, b, a), (1, i, j-3), (0, c, d))
                elif j < 3 <= i:
                    pay(g, (0, b, a), (-1, i-3, j), (0, c, d))
                elif i == j:
                    pay(g, (0, b, a), (0, c, d))

    for label, coeff in data["relations"]:
        r, *args = label
        c = tuple(evaluate(coeff, k) for k in PARAM)
        if r in ("H", "M"):
            a, b, *ij = args
            ring = [(1, *ij)] if r == "M" else []
            for k in range(6):
                pay(scale([1, -1][k//3], c), (0, a, k), (0, k, b), *ring)
        else:
            u, i, k = args
            if r == "L":
                pay(scale(-1, c), star(block(u)), (0, i, k))
                for j in range(3):
                    pay(c, star(block(u)), (1, i, j), (0, j+3, k))
            else:
                check(r == "R", "relation")
                pay(scale(-1, c), star(block(u)), (0, 3+i, k))
                for j in range(3):
                    pay(c, star(block(u)), (-1, i, j), (0, j, k))

    d = data["scale"]
    for j in range(3):
        for i in range(3):
            X, Y = (0, i, j), (0, i+3, j+3)
            for a in (X, Y):
                pay((-2*d,)*3, star(a), a)
            pay(tuple((4*d//100)*(20+19*k) for k in PARAM), star(X), Y)
        f = [(0, 0, j), (0, 3, j+3), (0, 1, j+3), (0, 5, j)]
        for a in f:
            for b in f:
                pay(tuple(d//40000*(20000-100*t-t*t) for t in (20, 39, 58)), star(a), b)
    check(all(a == O for a in result.values()), "raw trace difference")
    print("Raw traces", len(result), "all differences vanish", flush=True)


def run():
    with gzip.open(Path(__file__).with_name("cyclic.json.gz"), "rt") as f:
        data = json.load(f)
    check(data["scale"] > 0 and data["scale"] % 40000 == 0, "scale")
    check(data["domain"] == [20, 39, 100] and len(data["lower"]) == 3, "layout")
    matrices = []
    for entries in data["lower"]:
        B = [[O for _ in range(72)] for _ in range(72)]
        for i, j, c in entries:
            B[i][j] = B[j][i] = tuple(c)
        matrices.append(B)
    trace_check(data, matrices)
    for q, B in enumerate(matrices):
        check_matrix(B, q, data["scale"])


if __name__ == "__main__":
    run()
