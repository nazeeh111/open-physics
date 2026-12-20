"""Independent exact proof check for the three supplied qutrit witnesses.

Run Python 3.9+ on this file with one argument, first.json, middle.json or small.json.
To read the selected data from stdin, place '-' after that argument.
All matrix arithmetic uses integer pairs for Eisenstein coefficients.
Decimal output for positive margins is for display only.
"""

import itertools
import json
import math
import sys
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Do not disable assertions for this check.")
if len(sys.argv) not in [2, 3] or (len(sys.argv) == 3 and sys.argv[2] != "-"):
    raise SystemExit(
        "usage: python3 gram_direct.py first.json|middle.json|small.json [-]"
    )
file = Path(sys.argv[1])
case = file.name
if case not in ["first.json", "middle.json", "small.json"]:
    raise SystemExit("Choose first.json for c, middle.json for b or small.json for a.")
spec = json.load(sys.stdin) if len(sys.argv) == 3 else json.loads(file.read_bytes())
assert type(spec["den"]) is int and spec["den"] > 0
assert all(type(c) is int for c in spec["center"])
assert len(spec["forms"]) == 10

den = spec["den"]
scale = 9 * 1024 * 10000

# Build polynomials over the Eisenstein integers as monomial => a + b omega.
om = [(1, 0), (0, 1), (-1, -1)]


def mul(A, B):
    out = {}
    for k, (a, b) in A.items():
        for l, (c, d) in B.items():
            m = tuple(sorted(k + l))
            x, y = out.get(m, (0, 0))
            out[m] = (x + a * c - b * d, y + a * d + b * c - b * d)
    return {k: v for k, v in out.items() if v != (0, 0)}


def add(*sets):
    out = {}
    for Q in sets:
        for k, (a, b) in Q.items():
            x, y = out.get(k, (0, 0))
            out[k] = (x + a, y + b)
    return {k: v for k, v in out.items() if v != (0, 0)}


def sc(A, q):
    assert int(q) == q
    w = int(q)
    return {k: (w * a, w * b) for k, (a, b) in A.items()}


def real(A):
    assert all(not b for (a, b) in A.values())
    return {k: a for k, (a, b) in A.items() if a}


def mm(A, B):
    return [[add(*(mul(a, b) for a, b in zip(r, c))) for c in zip(*B)] for r in A]


def plus(A, B, s=1):
    return [[add(a, sc(b, s)) for a, b in zip(r, c)] for r, c in zip(A, B)]


def trace(A, B):
    return add(*(mul(a, b) for r, c in zip(A, zip(*B)) for a, b in zip(r, c)))


def matrix(labels, c=(1, 0)):
    A = [[{} for _ in range(3)] for _ in range(3)]
    for t in labels:
        x, y = freq[t]
        for j in range(3):
            i = (j + y) % 3
            A[i][j].update(mul({(t,): om[(x * y + x * i) % 3]}, {(): c}))
    return A


h = range(9)
k = range(9, 15)
u = (15, 16, 17)
v = (18, 19, 20)
freq = (
    [(a, b) for b in range(3) for a in range(3)]
    + [(a, b) for b in [1, 2] for a in range(3)]
    + [(a, 0) for a in range(3)]
    + [(0, b) for b in range(3)]
)
# M and its adjoint are scaled by 16. C is i*16*K, L and W are (32/d)*J' and (32i/d)*W'.
H = matrix(h)
C = matrix(k, (1, 2))
M = plus(matrix(h, (16, 0)), C)
Mad = plus(matrix(h, (16, 0)), C, -1)
X = matrix(u)
Y = matrix(v)
L = plus(mm(M, X), mm(X, Mad))
W = plus(mm(M, X), mm(X, Mad), -1)
HY = plus(mm(H, Y), mm(Y, H))
YL = plus(mm(L, Y), mm(Y, L))
AH = plus(mm(H, Y), mm(Y, H), -1)
AL = plus(mm(L, Y), mm(Y, L), -1)
if case == "first.json":
    beta, k0, k01, k1, g, s, e, e0, mu, d = map(
        F,
        ["1.309", "9.560", ".765", ".044", ".040", ".006", "8.28", "105", ".124", "1"],
    )
elif case == "middle.json":
    beta, k0, k01, k1, g, s, e, e0, mu, d = map(
        F,
        [
            "1.352",
            "10.95",
            ".760",
            ".034",
            ".032",
            ".005",
            "9.20",
            "141",
            ".107",
            "1.1",
        ],
    )
else:
    beta, k0, k01, k1, g, s, e, e0, mu, d = map(
        F,
        [
            "1.375",
            "12.075",
            ".720",
            ".027",
            ".024",
            ".004",
            "9.93",
            "172",
            ".095",
            "1.2",
        ],
    )
fH = d / 2
fJ = d / 32
fY = d * d / 64
fC = F(1, 16)
terms = [
    (HY, HY, fH**2),
    (AH, AH, -2 * k0 * fH**2),
    (HY, L, 2 * (1 + beta) * fH * fJ),
    (HY, YL, 2 * (1 - g) * fH * fY),
    (AH, AL, -4 * k01 * fH * fY),
    (L, L, fJ**2),
    (L, YL, 2 * fJ * fY),
    (YL, YL, (1 + s) * fY**2),
    (AL, AL, -2 * k1 * fY**2),
    (W, W, -(e + e0 * mu**2) * fJ**2),
    (W, C, -2 * e0 * mu * fJ * fC),
    (C, C, -e0 * fC**2),
]
left = real(
    mul(
        trace(H, H),
        add(*(sc(trace(a, b), co * 4 * den * scale / 9) for a, b, co in terms)),
    )
)
chi = trace(mm(Mad, M), X)


def mfr(items):
    return tuple(sum(freq[t][a] for t in items if t is not None) % 3 for a in range(2))


def mon(*items):
    return tuple(t for t in items if t is not None)


HH = list(itertools.combinations_with_replacement(h, 2))
HK = list(itertools.product(h, k))
us = (None,) + u
vs = (None,) + v
D = [
    mon(*ij, p, q, r)
    for ij in HH
    for p in us
    for q, r in itertools.combinations_with_replacement(vs, 2)
    if (p is not None or q is not None or r is not None)
    and mfr((*ij, p, q, r)) == (0, 0)
]
assert len(D) == len(spec["center"]) == len(set(D))
coeff = real(
    mul(sc(chi, F(scale, 768)), {w: (b, 0) for w, b in zip(D, spec["center"])})
)
print("from matrix products, terms lhs, center", len(left), len(coeff), flush=True)

# Each column list, including distinct constants and bias labels.
Z = defaultdict(list)
for i, j in HH + HK:
    for p, q in itertools.product(us, vs):
        if j < 9 and p is None and q is None:
            continue
        t = mon(i, j, p, q)
        Z[mfr(t)].append(t)
assert len(Z) == 9 and all(len(i) == 171 and len(set(i)) == 171 for i in Z.values())


def perm(a, b):
    table = {}
    for family in [h, k, u, v]:
        lookup = {freq[t]: t for t in family}
        for t in family:
            x, y = freq[t]
            table[t] = lookup[(a * x % 3, b * y % 3)]
    return table


cnj = perm(-1, -1)


def signs(A):
    result = defaultdict(int)
    for a, b in itertools.product([1, -1], repeat=2):
        pi = perm(a, b)
        for w, c in A.items():
            s = (a * b) ** sum(1 for t in w if t in k)
            result[tuple(sorted(pi[t] for t in w))] += s * c
    return {key: value for key, value in result.items() if value}


assert signs(left) == {w: 4 * c for w, c in left.items()}
chireal = real(chi)
assert signs(chireal) == {w: 4 * c for w, c in chireal.items()}
print("physical LHS and centering invariant, all sign transforms", flush=True)


def weights(axis):
    # Sum the three weighted phases explicitly, avoiding frequency projection.
    val = []
    for j in range(3):
        A = {(label,): om[j * freq[label][axis] % 3] for label in (u, v)[axis]}
        c1, c2, c3, c4, c5 = [(19, 5, 19, -5, 52), (5, 2, 27, -20, 100)][axis]
        a = add({(): (c1, 0)}, sc(A, c2))
        b = add({(): (c3, 0)}, sc(A, c4))
        val.append(sc(mul(a, b), c5))
    return {
        (i, r): real(
            add(
                *(
                    mul({(): om[(j * (r - i)) % 3]}, factor)
                    for j, factor in enumerate(val)
                )
            )
        )
        for i, r in itertools.product(range(3), repeat=2)
    }


E = list(map(weights, [0, 1]))


def check_spd(T):
    # Reverse ordering, rounded Cholesky of a smaller shift, explicit check of all row residuals.
    n = len(T)
    mult = 1 << 116
    reserve = mult * den // 10**11
    aa = [
        [T[min(i, j)][abs(i - j)] * mult for j in reversed(range(n))]
        for i in reversed(range(n))
    ]
    B = [[] for _ in range(n)]
    for i in range(n):
        b = B[i]
        piv = math.isqrt(aa[i][i] - reserve - sum(t * t for t in b))
        assert piv > 0
        for j in range(i + 1, n):
            num = aa[j][i] - sum(x * y for x, y in zip(B[j], b))
            B[j].append((num + piv // 2) // piv)
        b.append(piv)
    lo = min(
        sum(
            (aa[i][j] - sum(x * y for x, y in zip(B[i], B[j])))
            if i == j
            else -abs(aa[i][j] - sum(x * y for x, y in zip(B[i], B[j])))
            for j in range(n)
        )
        for i in range(n)
    )
    assert lo > 0
    return lo / (mult * den)


def contract(B, T):
    # Pair the sparse rows of B directly. Do not form the expanded matrix.
    right = defaultdict(int)
    for i, r1 in enumerate(B):
        for j, r2 in enumerate(B):
            t = T[min(i, j)][abs(i - j)]
            if not t:
                continue
            for h1, w1 in r1:
                for h2, w2 in r2:
                    right[(h1, h2)] += t * w1 * w2
    return right


outside = defaultdict(int, coeff)
lo = []
for ii, (B, T) in enumerate(spec["forms"]):
    size = (162, 163, 163, 164, 107, 107, 107, 107, 107, 107)[ii]
    assert len(B) == len(T) == size
    assert all(
        len(row) == size - i and all(type(a) is int for a in row)
        for i, row in enumerate(T)
    )
    lo.append(check_spd(T))
    if ii < 4:
        rows = [(z, 0) for z in Z[((ii % 2), (ii // 2))]]
        pref = scale * (1, 2, 2, 4)[ii]
    else:
        axis, b = divmod(ii - 4, 3)
        rows = []
        for j in range(3):
            for z in Z[(b, j) if axis else (j, b)]:
                if not set(z).intersection((u, v)[axis]):
                    rows.append((z, j))
        assert len(rows) == 117
        pref = scale // 30000
    bar = [tuple(cnj[x] for x in z) for z, j in rows]
    assert all(
        type(i) is type(x) is int and 0 <= i < len(rows) for row in B for i, x in row
    )
    for (a, b), c in contract(B, T).items():
        w = bar[a] + rows[b][0]
        if ii < 4:
            outside[tuple(sorted(w))] += pref * c
        else:
            for suffix, t in E[axis][(rows[a][1], rows[b][1])].items():
                outside[tuple(sorted(w + suffix))] += pref * c * t
    print("block", ii, "normalized positive lower bound", lo[-1], flush=True)
right = signs(outside)
disc = [w for w in set(left) | set(right) if left.get(w, 0) != right.get(w, 0)]
print(
    "exact expanded nonzero monomials",
    len(left),
    len(right),
    "discrepancies",
    len(disc),
    "minimum normalized margin",
    min(lo),
    flush=True,
)
if disc:
    print("first mismatch", disc[0], left.get(disc[0]), right.get(disc[0]))
assert not disc
