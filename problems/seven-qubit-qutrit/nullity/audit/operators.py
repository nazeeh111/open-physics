"""Direct matrix expansion of both families of smaller operators.

This uses exact Gaussian integers, and compares formal polynomials BEFORE
multiplication by the two-column minors. No stabilizer-state input is sampled.
"""

from collections import Counter
from itertools import product, combinations
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "checks"))
from rays import GI, I
import pauli
import sieve
from pauli import check
from angles import Angles
from free import Free
from branches import complete_choices, divide

U = (GI(1), I, GI(-1), -I)
J = range(4)
P = range(16)
Z = GI(0)
# Raw single-qubit basis in the order identity, X, Z, XZ.
raw = (((1, 0), (0, 1)), ((0, 1), (1, 0)), ((1, 0), (0, -1)), ((0, -1), (1, 0)))
M = [tuple(tuple(GI(z) for z in row) for row in a) for a in raw]
H = [tuple(tuple(U[int(i == 3)] * z for z in row) for row in a) for i, a in enumerate(M)]


def adj(A):
    return tuple(tuple(z.conj() for z in row) for row in zip(*A))


@lru_cache(5000)
def mul(A, B):
    return tuple(tuple(sum((x * y for x, y in zip(row, col)), Z) for col in zip(*B)) for row in A)


def trace(A):
    z = A[0][0] + A[1][1]
    check(z.a % 2 == z.b % 2 == 0, "half trace is integral")
    return GI(z.a // 2, z.b // 2)


@lru_cache(None)
def contraction(left, b, k, a):
    return trace(mul(left, mul(adj(M[b]), mul(M[k], M[a]))))


def site(j, n):
    return ((j >> n) & 1) + 2 * ((j >> (n + 2)) & 1)


def tensor(q):
    A, B = M[site(q, 1)], M[site(q, 0)]
    return tuple(tuple(A[i // 2][j // 2] * B[i % 2][j % 2] for j in J) for i in J)


def scale(A, v):
    return tuple(tuple(z * v for z in row) for row in A)


def clean(d):
    return {k: v for k, v in d.items() if v}


@lru_cache(None)
def angle_element(real, b, k, a, conj):
    # Tr(M_b^T M_k M_a rho) for a product density, using either rho or bar rho.
    terms = {(): U[0]}
    for n in (0, 1):
        next_terms = {}
        for r in J:
            if r == 3 and (n == 0 or real):
                continue
            w = contraction(H[r], site(b, n), site(k, n), site(a, n))
            if conj:
                w = w.conj()
            if not w:
                continue
            v = () if not r else ([None, (n,), (2 + n,), (4,)][r])
            for t, z in terms.items():
                next_terms[tuple(sorted(t + v))] = z * w
        terms = next_terms
    return terms


def audit_angles(y):
    m = Angles(y)
    X = sieve.context(y.key)[0]
    for f, u in m.coords:
        for j in X[f]:
            s = m.phi[j]
            if m.real:
                check(not angle_element(True, u, 0, s, True), "real cross term")
            else:
                # A bilinear product on one factor must be alternating.
                check(any((site(s, r) ^ site(u, r)) == 3 for r in (0, 1)), "complex cross term")
    tested = 0
    for h, V in m.ops.items():
        for z, k in V:
            got = Counter()
            for i, j, t, b, w in m.operator(h, z, k):
                ex = tuple(l for l, n in enumerate(t) for _ in range(n))
                got[i, j, ex] += U[b % 4] * w
            true = Counter()
            for i, (f, a) in enumerate(m.coords):
                for j, (g, b) in enumerate(m.coords):
                    if f ^ g != h:
                        continue
                    tested += 1
                    for t, c in angle_element(m.real, b, k, a, True).items():
                        true[i, j, t] += c * ((-1) ** ((f & z).bit_count()))
                    if h == 0:
                        for t, c in angle_element(m.real, 0, k, 0, False).items():
                            for u, d in angle_element(m.real, b, 0, a, True).items():
                                true[i, j, tuple(sorted(t + u))] += -c * d
            check(clean(got) == clean(true), ("product expansion", y.key, y.t, h, z, k))
    return tested


def six_site(m):
    # Undo the fibre-dependent Pauli changes with four by four matrices.
    g, a, b = m.y.key
    A = pauli.graph(g)
    D = pauli.project(a, b)
    raw_errors = [(w, d, x) for w, d, x in pauli.errors(g) if w and not (x | (d ^ A[x])) & m.bit]
    mats = [tensor(i) for i in P]
    for (w, d, x), (weight, h, k, signs) in zip(raw_errors, m.ops, strict=True):
        r, j = D[d]
        z = j + 4 * (a & x).bit_count() % 8 + 8 * ((b & x).bit_count() % 2)
        check((r, w) == (h, weight), "physical shift")
        for f in m.y.dim:
            op = mul(adj(mats[m.shift(f ^ h)]), mul(mats[m.phi[z]], mats[m.shift(f)]))
            factor = signs[f] * (-1) ** ((x & f).bit_count())
            target = tuple(tuple(M[k][i // 2][j // 2] * int(i % 2 == j % 2) for j in J) for i in J)
            check(op == scale(target, factor), "six-site action")


def audit_free(y):
    m = Free(y)
    six_site(m)
    total = 0
    G = {(d, c, k): contraction(H[k], d, 0, c) for d, c, k in product(J, repeat=3)}
    for missing in J:
        rows = iter(m.coefficients(missing))

        def compare(h, op, mass=False):
            nonlocal total
            h0, mass0, V = next(rows)
            check(h0 == h and mass == mass0, "coefficient labels")
            expected = Counter()
            for i, (f, c) in enumerate(m.coords):
                for j, (r, d) in enumerate(m.coords):
                    if f ^ r == h:
                        total += 1
                        for a, q in op(f, d, c):
                            expected[i, j, a] += q
            got = Counter()
            for i, j, u, t, x in V:
                check(u in (0, 1, 2, 4), "axis variable")
                got[i, j, u.bit_length()] += U[t % 4] * x
            check(clean(expected) == clean(got), ("free-site operator", y.key, missing, h))

        for weight, h, k, sg in m.ops:
            if not any(f ^ h in y.dim for f in y.dim):
                continue
            if weight == 1:
                for l in J:
                    compare(h, lambda f, d, c: [(0, contraction(M[l], d, k, c) * sg[f])])
            else:

                def double(f, d, c):
                    Y = mul(adj(M[d]), mul(H[k], M[c]))
                    yield 0, trace(Y) * sg[f]
                    for j in (1, 2, 3):
                        yield j, -trace(mul(H[j], Y)) * sg[f]
                    if not h:
                        yield 0, -G[d, c, k]
                        yield k, G[d, c, 0]

                compare(h, double)
        for x, z in combinations((1, 2, 3), 2):
            compare(0, lambda f, d, c: [(z, G[d, c, x]), (x, -G[d, c, z])])
        if missing:
            compare(0, lambda f, d, c: [(0, G[d, c, missing])])
        for k in (1, 2, 3):
            compare(0, lambda f, d, c: [(0, G[d, c, k]), (k, -2 * G[d, c, 0])], True)
        check(next(rows, None) is None, "unexpected operator")
    return total


def run(groups):
    counts = Counter()
    for k in (10, 72, 18, 19, 73, 76, 78, 82, 83, 86, 96, 97, 117, 127, 128):
        ((L, y),) = divide(groups[k])
        check(not L, "unrestricted product or free-site branch")
        if k in (10, 72):
            counts["free"] += audit_free(y)
        else:
            for z in complete_choices(y):
                counts["angles"] += audit_angles(z)
    return dict(counts)


if __name__ == "__main__":
    print(run(list(sieve.groups())))
