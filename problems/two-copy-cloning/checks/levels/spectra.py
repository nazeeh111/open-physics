"""Integer checks for spectral projection tables in two-copy quantum cloning.

No numerical solver, linear algebra package or external data besides the
three JSON files is used. With no arguments, check all the tables.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
R = range(4)
D = list(product(R, repeat=2))
S = [[1 - 2*int(a == b) for b in R] for a in R]
UNIT = [int(i == j) for i, j in D]


def generators():
    """Actions on the 256 indices, in each label's own address basis."""
    for t in R:
        pos = list(R)
        sign = [1]*4
        if t < 3:
            pos[t], pos[t+1] = pos[t+1], pos[t]
        else:
            sign[:2] = [-1, -1]
        dual = [[sum(S[a][pos[k]]*sign[k]*S[k][b] for k in R)
                 for b in R] for a in R]
        assert all(sum(abs(x) for x in row) == 4 for row in dual)
        pos2 = []
        sign2 = []
        for j in R:
            a, = [i for i in R if abs(dual[i][j]) == 4]
            pos2.append(a)
            sign2.append(dual[a][j]//4)
        r = []
        for p, a, b in product(range(16), R, R):
            v, w = (pos, sign) if p < 8 else (pos2, sign2)
            q = 8*(p//8) + v[p%4] + 4*((p//4 % 2) ^ (w[p%4] < 0))
            r.append((16*q+4*v[a]+v[b], w[a]*w[b]))
        yield r
    yield [(x ^ 128, 1) for x in range(256)]
    yield [(16*p+4*b+a, 1) for p in range(16) for a, b in D]


@lru_cache(None)
def pattern(symmetric):
    """Signed, one-based indices in order of the first orbit representative."""
    g = list(generators())
    table = [[None]*256 for _ in range(256)]
    used = 0
    for i, j in product(range(256), repeat=2):
        if table[i][j] is not None:
            continue
        reached = {(i, j): 1}
        todo = [(i, j)]
        vanish = False
        while todo:
            a, b = todo.pop()
            s = reached[a, b]
            for k in range(len(g) + int(symmetric)):
                if k == len(g):
                    u, v, r = b, a, s
                else:
                    u, f = g[k][a]
                    v, h = g[k][b]
                    r = s*f*h
                if (u, v) in reached:
                    vanish |= reached[u, v] != r
                else:
                    reached[u, v] = r
                    todo.append((u, v))
        if not vanish:
            used += 1
        for (a, b), sig in reached.items():
            assert table[a][b] is None
            table[a][b] = 0 if vanish else sig*used
    assert used == (90 if symmetric else 128)
    return table


def indices(k):
    assert k in (1, 2)
    def entry(i, j):
        a, b = i//256, j//256
        if a > b:
            return entry(j, i)
        code = pattern(a == b)[i%256][j%256]
        offset = 0 if b == 0 else 90 if a == 0 else 218
        return (offset + abs(code)) * ((code > 0) - (code < 0))
    return [[entry(i, j) for j in range(256*k)] for i in range(256*k)]


def pair(G, p, q):
    return [[G[16*p+4*a+b][16*q+4*c+d] for b, d in D] for a, c in D]


def partial(G, p):
    return [[sum(G[16*p+4*u+a][16*p+4*u+b] for u in R)
             for b in R] for a in R]


def tensor_cap(h):
    return [[h[a][b]*int(c == d) for b, d in D] for a, c in D]


def same_basis(i, j):
    return (i % 16)//8 == (j % 16)//8


def twice(i, j, a, b):
    return 2*int(a == b) if same_basis(i, j) else S[a][b]


def sign(i):
    return 1-2*(i//4 % 2)


def statistic(add, G, weights, s, beta):
    """Coefficients of 4 r + 8 (s g + h)/(s^2-1) - beta N.

    add(code, coefficient) accumulates either a signed orbit coefficient
    or its evaluation on a fixed table.
    """
    for p, u in enumerate(weights):
        for a, b in D:
            add(G[16*p+4*a+b][16*p+4*a+b], -beta*u*u)
        for q, v in enumerate(weights):
            r = sign(p)*sign(q)*u*v
            if p%16 < 8 <= q%16:
                for a, b, c, d in product(R, repeat=4):
                    add(G[16*p+4*a+b][16*q+4*c+d],
                        r*S[p%4][q%4]*S[a][c]*S[b][d])
            for a, c in D:
                scale = 4*r*twice(p, q, a, c)/(s*s-1)
                add(G[16*p+4*(p%4)+a][16*q+4*(q%4)+c], s*scale)
                add(G[16*p+4*(p%4)+a][16*q+4*c+(q%4)], scale)


def upper(path):
    data = json.loads(path.read_text())
    s = F(data["s"])
    assert s == F("5.19335312") and (s+4)/16 == F("0.57458457")
    scale = data["scale"]
    beta = F(data["beta_units"], scale)
    forms = data["forms"]
    assert [len(rows) for rows in forms] == [52, 7, 15, 6, 11, 11, 6, 7]
    assert type(scale) is int and scale == 10**14
    assert beta == F("5.19335304903736")
    assert all(type(x) is int for rows in forms for row in rows for x in row)
    assert len(data["eq"]) == 48 and all(type(x) is int for x in data["eq"])
    G = indices(1)
    error = [F(0) for _ in range(91)]
    def add(i, c):
        if i:
            error[abs(i)] += c if i > 0 else -c
    statistic(add, G, [1]*16, s, beta)

    def term(i, x):
        add(i, F(x, scale**2))

    for b, rows in enumerate(forms):
        n = 256 if b == 0 else 16
        assert all(len(row) == n for row in rows)
        cols = list(zip(*rows, strict=True))
        for i, j in product(range(n), repeat=2):
            x = sum(a*c for a, c in zip(cols[i], cols[j], strict=True))
            if not x:
                continue
            if b == 0:
                term(G[i][j], x)
                continue
            a, c = D[i]
            h, d = D[j]
            def at(p):
                return G[4*a+h][16*p+4*c+d]
            if b < 6:
                term(at((0, 1, 4, 8, 9)[b-1]), x)
            else:
                if c == d:
                    for v in R:
                        term(G[4*v+a][4*v+h], x)
                for p in range(8*(b-6), 8*(b-5)):
                    term(at(p), -x)

    # Subtract the entries of T_{01} I, T_{04} I and R_{00} I.
    for t, y in enumerate(data["eq"]):
        q, i = divmod(t, 16)
        a, c = D[i]
        for j in R:
            def entry(p):
                return G[4*a+j][16*p+4*c+j]
            if q < 2:
                term(entry((1, 4)[q]), -scale*y)
            else:
                term(G[4*j+a][4*j+c], -scale*y)
                for p in range(8):
                    term(entry(p), scale*y)
    # Every coordinate is at most N/16 by symmetry and Gram positivity.
    err = sum(map(abs, error))
    assert err < F(3, 10**8) and beta+err/16 < s
    print("Flat spectrum parameter", s, "price", beta)
    print("Absolute sum", err)
    print("Strict probability comparison", (s+4)/16)
    return error


def strict(A, omit=None):
    """Positive definite, optionally on a coordinate hyperplane."""
    M = [[x << 24 for j, x in enumerate(row) if j != omit]
         for i, row in enumerate(A) if i != omit]
    n = len(M)
    assert all(len(r) == n for r in M)
    assert all(M[i][j] == M[j][i] for i in range(n) for j in range(i))
    lowest = None
    for i, a in enumerate(M):
        p = a[i]
        assert p > 0, (n, i, p)
        lowest = p if lowest is None else min(p, lowest)
        for j in range(i+1, n):
            row = M[j]
            v = a[j]
            if v:
                for k in range(j, n):
                    row[k] -= v*a[k]//p
            row[j] -= n-i-1
    return lowest


def positive(A, null):
    assert all(A[i][j] == A[j][i] for i, j in product(range(16), repeat=2))
    if null:
        assert all(sum(x*t for x, t in zip(r, UNIT, strict=True)) == 0 for r in A)
        strict(A, 0)
    else:
        strict(A)


def family(G, q):
    """List all nonzero spectral labels on side q (0 or 8)."""
    return [j for j in range(len(G)//16) if same_basis(j, q)]


def complete(G, m):
    labels = range(len(G)//16)
    H = [partial(G, p) for p in labels]
    h = [x for t in H for row in t for x in row]
    assert all(sum(B[j][j] for j in R) > 0 for B in H)
    print("Block Gram with identity, order", len(G)+1, flush=True)
    assert all(H[p][a][b] == H[p][b][a] for a, b in D for p in labels)
    pivot = strict([[m]+h] + [[x]+r for x, r in zip(h, G, strict=True)])
    print("Smallest reduced pivot", pivot, flush=True)
    # Check each nonzero pair and each intersection with the zero projections.
    for p in labels:
        for side in (0, 8):
            U = tensor_cap(H[p])
            for j in family(G, side):
                V = pair(G, p, j)
                positive(V, p != j and same_basis(p, j))
                if p == j:
                    assert [sum(x*t for x, t in zip(r, UNIT, strict=True)) for r in V] == [
                        H[p][a][b] for a, b in D]
                for b, row in zip(U, V, strict=True):
                    for i, e in enumerate(row):
                        b[i] -= e
            positive(U, same_basis(p, side))
            other = [[int(a == b)*H[p][c][d]
                      - sum(G[16*j+4*a+b][16*p+4*c+d] for j in family(G, side))
                      for b, d in D] for a, c in D]
            positive(other, same_basis(p, side))
    # P_{a,0} = I - sum of the positive and negative spectral projections.
    for a in (0, 8):
        for b in (0, 8):
            L = family(G, a)
            J = family(G, b)
            A = [[sum(H[p][i][j] for p in L) for j in R] for i in R]
            B = [[sum(H[p][i][j] for p in J) for j in R] for i in R]
            assert sum(A[i][i] for i in R) < 4*m
            W = [[m*int(i == j and c == d) - A[i][j]*int(c == d)
                  - B[c][d]*int(i == j)
                  + sum(G[16*p+4*i+j][16*q+4*c+d] for p in L for q in J)
                  for j, d in D] for i, c in D]
            positive(W, False)
            if a == b:
                assert [sum(x*t for x, t in zip(r, UNIT, strict=True)) for r in W] == [
                    m*int(i == j)-A[i][j] for i, j in D]
    print("Pair tests", (len(H)+2)**2)


def lower(path, levels, trial):
    doc = json.loads(path.read_text())
    assert list(map(F, doc["levels"])) == levels
    c, m = doc["columns"], doc["private"]
    k = len(levels)
    assert len(c) == (90 if k == 1 else 308)
    assert all(type(j) is int for j in c+[m]) and m == 16*10**18
    w = [0]+c+[-x for x in reversed(c)]
    G = [[w[k] for k in row] for row in indices(k)]
    complete(G, m)
    s = trial*16-4
    value = F()
    def add(t, a):
        nonlocal value
        value += t*a
    statistic(add, G, [x for x in levels for _ in range(16)], s, s)
    n = sum(levels[i//256]**2*row[i] for i, row in enumerate(G))
    assert n > 0 and value/n > (F(7, 10**8) if k == 1 else F(4, 10**4))
    margin = value/n
    print("Relaxation exceeds", trial, "by a positive test residual of", margin)
    if k == 2:
        # Keep all projections and change only the second magnitude.
        def excess(t):
            nonlocal value
            value = F()
            statistic(add, G, [1000]*16+[t]*16, s, s)
            return value * F(12763638750, 640)
        a = -70712805856667740855229649
        b = 46260769930323053151195250000
        c0 = -7546763716059669420493636800000
        for t in (315, 325, 340):
            assert excess(t) == (a*t+b)*t+c0 > 0
        assert a < 0
        print("Concave comparison at both endpoints and at 325 verified.")
    return margin


def run():
    if not __debug__:
        raise RuntimeError("assertions required")
    upper(HERE/"flat-price.json")
    lower(HERE/"flat-table.json", [F(1)], F("0.57458456"))
    lower(HERE/"two-level-table.json", [F(1), F(1, 3)], F("0.5756"))


if __name__ == "__main__":
    run()
