"""Direct exact checks over the Eisenstein integers, using no checker code."""

if not __debug__:
    raise RuntimeError("Run these tests without Python optimization")

from pathlib import Path
from itertools import product, combinations_with_replacement as cmb
from fractions import Fraction as Q
from collections import Counter
import json, gzip

M = 10**8
A = Path(__file__).resolve().parent.parent / "grams"
# Eisenstein pairs represent a+b*omega. Matrices have size three.
Z = (0, 0)
E = (1, 0)
r = range(3)


def scalar(k, z):
    return (z[0] * k, z[1] * k)


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c - b * d


def conj(z):
    return z[0] - z[1], -z[1]


def total(it):
    u = v = 0
    for a, b in it:
        u += a
        v += b
    return u, v


def mat(fn):
    return tuple(tuple(fn(i, j) for j in r) for i in r)


def diag(*v):
    return mat(lambda i, j: (v[i], 0) if i == j else Z)


I = diag(1, 1, 1)


def scale(k, B):
    return mat(lambda i, j: scalar(k, B[i][j]))


def aplus(B, C):
    return mat(lambda i, j: add(B[i][j], C[i][j]))


def prod(B, *args):
    for C in args:
        B = mat(lambda i, j: total(mul(B[i][k], C[k][j]) for k in r))
    return B


def star(B):
    return mat(lambda i, j: conj(B[j][i]))


def tr(B):
    p, q = total(B[i][i] for i in r)
    assert not q and not p % 3
    return p // 3


def re(B):
    p, q = total(B[i][i] for i in r)
    return Q(2 * p - q, 6)


def anticom(B, C):
    return aplus(prod(B, C), prod(C, B))


def o(k):
    return (E, (0, 1), (-1, -1))[k % 3]


S = mat(lambda i, j: E if i == (j + 1) % 3 else Z)
D = mat(lambda i, j: o(i) if i == j else Z)
P = mat(lambda i, j: E if i == (-j) % 3 else Z)
F = mat(lambda i, j: o(i * j))
weyl = [
    mat(lambda i, j: mul(o(a * b), v[i][j]))
    for a in r
    for b in r
    for v in [prod([I, D, prod(D, D)][b], [I, S, prod(S, S)][a])]
]
for i, j in product(range(9), repeat=2):
    assert tr(prod(star(weyl[i]), weyl[j])) == int(i == j)
    a, b = divmod(i, 3)
    c, d = divmod(j, 3)
    result = weyl[3 * ((a + c) % 3) + (b + d) % 3]
    assert prod(weyl[i], weyl[j]) == mat(
        lambda h, k: mul(o(2 * (b * c - a * d)), result[h][k])
    )


def get_coords(B):
    out = []
    for W in weyl:
        a, b = total(mul(conj(W[i][j]), B[i][j]) for i in r for j in r)
        assert a % 3 == b % 3 == 0
        out.append((a // 3, b // 3))
    return tuple(out)


def orbit_samples(T, U, V):
    # Direct action on the three actual matrices, followed by trace projection.
    for parity, anti, W in product((0, 1), (0, 1), weyl):

        def move(B):
            if anti:
                B = mat(lambda i, j: conj(B[i][j]))
            if parity:
                B = prod(P, B, P)
            return get_coords(prod(W, B, star(W)))

        t, u, v = map(move, (T, U, V))
        assert not any(u[i] != Z for i in range(3, 9))
        assert not any(v[i] != Z for i in range(9) if i % 3)
        s = u[:3] + v[::3]
        assert total(s[:3])[1] == total(s[3:])[1] == 0
        yield t, s, (total(s[:3])[0], total(s[3:])[0])


def setup(singular):
    if singular:
        vec = [E, (-1, 1), Z]
        T = scale(3, mat(lambda i, j: mul(vec[i], conj(vec[j]))))
        u = (1, -2, 1)
        v = (3, -2, -1)
        L = 10_000
    else:
        T = scale(
            3,
            (
                ((9, 0), (1, 2), (-2, 1)),
                (conj((1, 2)), (5, 0), (2, 1)),
                (conj((-2, 1)), conj((2, 1)), (11, 0)),
            ),
        )
        u = (4, -5, 1)
        v = (2, 3, -5)
        L = 200_000
    assert star(T) == T
    T2 = prod(T, T)
    e = tr(T2)

    def center(B):
        return aplus(scale(e, B), scale(-tr(prod(T2, B)), I))

    U = center(scale(3, diag(*u)))
    V = center(prod(F, diag(*v), star(F)))
    assert tr(prod(T2, U)) == tr(prod(T2, V)) == 0
    assert prod(U, V) != prod(V, U)
    assert prod(T, U) != prod(U, T) and prod(T, V) != prod(V, T)
    if singular:
        assert T2[2][2] == Z and U[0][0] == U[2][2]
    else:
        assert all(x != Z for x in get_coords(T))
        assert get_coords(U)[0] != Z and get_coords(V)[0] != Z
    return T, U, V, e, L


def pairs(spec):
    return [(int(i) - 1, int(j) - 1) for i, j in spec.split()]


# Hand-coded manuscript conventions. Z entries here are multiplied by 4.
def functionals(T, U, V, e, L, bounded):
    C = anticom(U, V)
    cols = [scale(4, B) for B in [U, V, prod(U, U), prod(V, V)]] + [
        scale(2, C),
        anticom(U, C),
        anticom(V, C),
    ]
    deg = [(1, 0), (0, 1), (2, 0), (0, 2), (1, 1), (2, 1), (1, 2)]
    if bounded:
        N = pairs("11 22 12 13 24 33 44 15 25 55")
        D = list(cmb(range(5), 2)) + pairs("16 17 26 27")
    else:
        N = pairs("11 22 12 24 44 15 25 55")
        D = pairs("11 12 14 15 22 23 24 25 44 45 55 17 26 27")
    terms = []
    for signed, positions in enumerate((N, D)):
        for i, j in positions:
            basic = re(prod(T, T, cols[i], cols[j]))
            cost = (basic + 2 * re(prod(T, cols[i], T, cols[j]))) / 3
            term = Q(e * (1 if i == j else 2), 16) * (-cost if signed else basic)
            terms.append((term, deg[i][0] + deg[j][0], deg[i][1] + deg[j][1]))
    if not bounded:
        term = e * tr(prod(U, U)) * (tr(prod(T, T, V, V)) - tr(prod(T, V, T, V)))
        assert term > 0
        terms.append((term, 2, 2))
    assert all(val for val, m, n in terms)  # a one-unit perturbation is visible
    return terms, [i != j for i, j in N + D] + ([] if bounded else [False])


def make_columns(t, s, L, bounded):
    out = [[] for i in range(9)]
    for n in (1, 2):
        for w in cmb(range(6), n):
            if not bounded and sum(i < 3 for i in w) > 1:
                continue
            sm = scalar(L, s[w[0]]) if n == 1 else mul(s[w[0]], s[w[1]])
            for i, j in cmb(range(9), 2):
                b = (i % 3 + j % 3 + sum(k for k in w if k < 3)) % 3
                a = (i // 3 + j // 3 + sum(k - 3 for k in w if k >= 3)) % 3
                out[b + 3 * a].append(mul(mul(t[i], t[j]), sm))
    assert {len(g) for g in out} == {135 if bounded else 105}
    return out


def prepare(g, transforms, L, bounded):
    # For each local factor retain its actual eigenvalue. Precompute
    # integer coefficients of H for the 36 grouped evaluations.
    bases = [basis for basis, H in g["forms"]]
    vecs = [Counter() for _ in bases]
    for t, s, lambdas in transforms:
        cols = make_columns(t, s, L, bounded)
        for idx in range(len(bases)):
            if idx < 4:
                lam = None
                col = cols[(0, 1, 3, 4)[idx]]
            else:
                axis = (idx - 4) // 3 if bounded else 1
                b = (idx - 4) % 3
                ids = [k + 3 * b if axis == 0 else b + 3 * k for k in r]
                col = [val for j in ids for val in cols[j][:30]]
                lam = lambdas[axis]
            y = tuple(total(scalar(v, col[j]) for j, v in row) for row in bases[idx])
            # Quotient by a common cube-root phase, only after evaluating L.
            key = min(tuple(mul(o(k), v) for v in y) for k in r)
            vecs[idx][lam, key] += 1
    by_form = []
    for vs in vecs:
        lookup = {}
        for (lam, y), mult in vs.items():
            n = len(y)
            row = lookup.setdefault(lam, [0] * (n * (n + 1) // 2))
            p = 0
            for i, (a, b) in enumerate(y):
                row[p] += mult * (a * a - a * b + b * b)
                p += 1
                for c, d in y[i + 1 :]:
                    row[p] += mult * ((2 * a - b) * c + (2 * b - a) * d)
                    p += 1
            assert p == len(row)
        by_form.append(lookup)
    return bases, by_form


def verify(g, cache, fn, L, bounded):
    a, b, w = g["scales"]
    c = g["coefficients"]
    fn, offdiag = fn
    assert len(fn) == len(c) == len(offdiag)
    k = [val * Q(a, L * M) ** n * Q(b, L * M) ** m for val, n, m in fn]
    lhs = sum(q * r for q, r in zip(k, c)) / g["common"]
    bases, by_form = cache
    rhs = 0
    wrong = 0
    for j, (basis, H) in enumerate(g["forms"]):
        assert bases[j] == basis
        tri = [a for r in H for a in r]
        for lam, matrix in by_form[j].items():
            assert len(matrix) == len(tri)
            num = sum(t * z for t, z in zip(tri, matrix))
            assert num >= 0
            if j < 4:
                q = (1, 2, 2, 4)[j]
                qbad = q
            else:
                axis = (j - 4) // 3 if bounded else 1
                d = g["bounds"][axis if bounded else 0]
                s = g["bounds"][2] if bounded else 0
                low = Q(-M - d - s, M)
                high = Q(M - d + s, M)
                x = Q((a, b)[axis] * lam, L * M)
                assert low <= x <= high
                q = Q(w, M) * (x - low) * (high - x)
                qbad = Q(w, M) * (-x - low) * (high + x)
            rhs += q * num
            wrong += qbad * num
    scale = 36 * g["den"] * L**4
    assert lhs == rhs / scale and lhs > 0, (g["id"], lhs, rhs / scale)
    assert wrong != rhs, ("localization sign insensitive", g["id"])
    assert (
        lhs
        != sum(q * r * (Q(1, 2) if off else 1) for q, r, off in zip(k, c, offdiag))
        / g["common"]
    )
    return len(k)


def run(singular):
    T, U, V, e, L = setup(singular)
    transforms = list(orbit_samples(T, U, V))
    print(
        "sample",
        ("singular" if singular else "positive definite"),
        "tr(T^2)",
        e,
        "L",
        L,
        "eigenvalues",
        [sorted({ls[k] for t, s, ls in transforms}) for k in (0, 1)],
    )
    count = 0
    for kind in "BUT":
        bounded = kind == "B"
        fn = functionals(T, U, V, e, L, bounded)
        cache = None
        gs = sorted(A.glob(kind + "*.gz"))
        if singular:
            gs = gs[:1]
        assert gs
        for f in gs:
            g = json.loads(gzip.decompress(f.read_bytes()))
            if cache is None:
                cache = prepare(g, transforms, L, bounded)
            count += verify(g, cache, fn, L, bounded)
        print(kind, "exact matrix comparisons", len(gs), "with local-sign controls")
    assert count == (75 if singular else 29 * 44 + 23 * 33)
    print("sensitive coordinates", count)


if __name__ == "__main__":
    run(False)
    run(True)
