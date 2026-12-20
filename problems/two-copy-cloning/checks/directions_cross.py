#!/usr/bin/env python3
"""Verify the certificate in directions.tex by polynomial reconstruction.

Expand all forms over Q[x] and compare with rational interpolation.
The verifier uses the Python standard library.
"""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb, lcm
from pathlib import Path
from platform import python_version
from sys import argv

PAPER = Path(__file__).resolve().parents[1] / "paper" / "directions.tex"
SHA = "0ed52c0b599b0a057e9819a5566c48c4c5d89aa06376003968011f39d6fb5997"
A = range(4)
S = (0, 1)
T = (2, 3)
EPS = Q(1, 10**6)
NODES = tuple(Q(j, 4) for j in range(5)) + (Q(1, 5),)


class Poly:
    """Dense polynomials over Q, ascending powers in x = 100 t - 38."""

    def __init__(self, *coeff):
        c = list(map(Q, coeff))
        while c and not c[-1]:
            c.pop()
        self.c = tuple(c)

    def __bool__(self):
        return bool(self.c)

    def __eq__(self, other):
        return self.c == poly(other).c

    def __repr__(self):
        return "[" + ",".join(map(str, self.c)) + "]"

    def __call__(self, x):
        val = Q()
        for a in self.c[::-1]:
            val = val * x + a
        return val

    def __add__(self, other):
        y = poly(other)
        if not self or not y:
            return self if self else y
        c = list(self.c) + [0] * max(0, len(y.c) - len(self.c))
        for i, a in enumerate(y.c):
            c[i] += a
        return Poly(*c)

    __radd__ = __add__

    def __neg__(self):
        return Poly(*(-a for a in self.c))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        y = poly(other)
        if not self or not y:
            return Poly()
        c = [0] * (len(self.c) + len(y.c) - 1)
        for i, a in enumerate(self.c):
            for j, b in enumerate(y.c):
                c[i + j] += a * b
        return Poly(*c)

    __rmul__ = __mul__


def poly(a):
    return a if isinstance(a, Poly) else Poly(a)


X = Poly(0, 1)
tt = (38 + X) * Q(1, 100)
tlambda = (2 - tt - tt * tt) * Q(1, 4)


def mat(m, n, f):
    return [[f(i, j) for j in range(n)] for i in range(m)]


def square(n, f):
    return mat(n, n, f)


def tr(a):
    return list(map(list, zip(*a, strict=True)))


def dot(a, b):
    return sum(u * v for u, v in zip(a, b, strict=True) if u and v)


def mul(a, b):
    bt = tr(b)
    return [[dot(row, col) for col in bt] for row in a]


def at(a, x):
    return [[poly(u)(x) for u in row] for row in a]


def degree(a):
    return max(len(poly(u).c) - 1 for row in a for u in row)


def frac_inputs(source):
    data = Path(source).read_bytes()
    assert sha256(data).hexdigest() == SHA
    blocks = data.decode().split(r"\begin{verbatim}")[1:]
    assert len(blocks) == 2
    lo, hi = [list(map(int, b.split(r"\end{verbatim}")[0].split())) for b in blocks]
    assert len(lo) == len(hi) == 124
    return [Poly(a * EPS, (b - a) * EPS) for a, b in zip(lo, hi)]


def decode(data):
    j = [None] + data[:9]
    it = iter(data[9:])
    d = {}
    counts = []

    def split(i):
        return i in (3, 4)

    for b, r in product(range(2), range(3)):
        n = 6 + b
        g = square(n, lambda i, k: 0)
        k = 0
        for row in range(n):
            for col in range(row + 1):
                if b == 0 and r < 2 and split(row) != split(col):
                    continue
                if (b, r, row, col) == (0, 0, 2, 0) or ((b, r) == (1, 0) and row < 5):
                    continue
                g[col][row] = g[row][col] = next(it)
                k += 1
        counts.append(k)
        d[b, r] = g
    assert next(it, None) is None
    d[0, 0][2][0] = d[0, 0][0][2] = 1 + d[0, 1][2][0]
    h = square(
        5,
        lambda i, k: (
            0 if split(i) != split(k) else sum(d[0, r][i][k] for r in range(3))
        ),
    )
    for i, k in product(range(5), repeat=2):
        d[1, 0][i][k] = h[i][k] - d[1, 1][i][k] - d[1, 2][i][k]
        assert h[i][k] == sum(d[1, r][i][k] for r in range(3))
        if split(i) != split(k):
            assert d[0, 0][i][k] == d[0, 1][i][k] == 0
    for g in d.values():
        assert g == tr(g) and degree(g) <= 1
    print("Decoded 2 x 124 integers. Counts per Gram after nine j values:", counts)
    return j, d, h


# sqrt(2) * change of basis from (a,b,c,d) to e. A pair of factors
# removes square roots exactly, for both M and symmetric matrices.
P = [[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1]]
assert mul(P, tr(P)) == square(4, lambda i, j: 2 * (i == j))


def change(m):
    r = mul(mul(P, m), tr(P))
    return [[Q(1, 2) * u for u in row] for row in r]


def encoded_pair(i, nu, idx):
    # Apply the paper's vector-to-matrix prescription to one unit column.
    v, m, s, n, r, own, other = [int(idx == k) for k in range(7)]
    sign = (-1) ** (i + nu if i in S and nu in T else i)
    n *= sign
    r *= sign
    out = change([[0] * 4, [0] * 4, [m, 0, tt * v - m, n], [r, 0, -r, s]])
    assert all(u == 0 for row in out[:2] for u in row)
    ell = [0] * 4
    ell[i] = own
    if i in S:
        ell[2] = ell[3] = v
    else:
        ell[i ^ 1] = other
    return [v, m, s, n, r] + [z for row in out for z in row] + ell


def moments(d, h):
    # Each 25 x 25 covariance contains signed coordinates, all sixteen
    # entries of M in row order in the e basis, and the four ell entries.
    cov = {}
    common = []
    for i in A:
        for nu in A:
            gram = d[int(i in T), min(nu, 2)]
            coeff = tr([encoded_pair(i, nu, k) for k in range(len(gram))])
            raw = mul(mul(coeff, gram), tr(coeff))
            rho = Q(1, 1 if nu in S else 2)
            cov[i, nu] = [[rho * u for u in row] for row in raw]
        total = square(21, lambda j, k, i=i: sum(cov[i, nu][j][k] for nu in A))
        assert [row[:5] for row in total[:5]] == h
        common.append([row[5:] for row in total[5:]])
    assert all(g == common[0] for g in common)
    assert degree(common[0]) <= 3
    c = square(4, lambda j, k: sum(common[0][4 * r + j][4 * r + k] for r in A))
    # Reconstruct M^T M a second way using the signed 5-dimensional H.
    ac = [[0, 1, 0, 0, 0], [0] * 5, [tt, -1, 0, 0, 0], [0, 0, 0, 1, 0]]
    ad = [[0, 0, 0, 0, 1], [0] * 5, [0, 0, 0, 0, -1], [0, 0, 1, 0, 0]]
    ck = [mul(mul(row, h), tr(row)) for row in [ac, ad]]
    assert change(square(4, lambda r, s: ck[0][r][s] + ck[1][r][s])) == c
    print("All four signed 5x5 moments match H. All 256 M-entry pair moments")
    print("agree across labels as polynomial identities. C agrees in both bases.")
    return cov, c


def shifted_tables(j, d, c):
    # Build t L_a and t beta. This cancels every 1/t before arithmetic.
    u0, u1 = [d[0, 0][0][k] + d[0, 1][0][k] for k in [0, 1]]
    r0 = d[0, 2][0][4]
    t = tt
    L = change(
        [
            [j[1] + t - 1 - 2 * t * u1, 0, -j[1], 0],
            [0] * 4,
            [-j[1], 0, j[1] + 2 * t * (1 - t * u0 + u1), 0],
            [0, 0, 0, j[2]],
        ]
    )
    tl = square(4, lambda i, k: t * L[i][k])
    off = 2 * tlambda - t * j[4] + 2 * t * t * r0
    tk = change(
        [
            [t * (4 + j[4] - t * j[3] - 4 * t * r0), 0, off, 0],
            [0, t * j[3], 0, 0],
            [off, 0, t * j[4], 0],
            [0, 0, 0, t * j[5]],
        ]
    )
    mean = square(4, lambda i, k: int(i == k) - Q(1, 4) * tlambda - t * c[i][k])
    tables = [
        square(4, lambda i, k, s=s: 2 * mean[i][k] - tl[i][k] + s * tk[i][k])
        for s in [1, -1]
    ] + [tl, tl]
    assert all(L == tr(L) and degree(L) <= 4 for L in tables)
    assert square(4, lambda i, k: sum(L[i][k] for L in tables)) == square(
        4, lambda i, k: 4 * mean[i][k]
    )
    return tables


def coords(h, s):
    return [
        (i, k, l)
        for i, k, l in product(range(5), A, A)
        if (k < l or (s == 1 and k == l))
        and (i == 4 or ((i ^ k ^ l) == h and (k in T or k == i) and (l in T or l == i)))
    ]


def form(h, s, j, H, cov, tables):
    labels = coords(h, s)
    n = len(labels)
    z = 4
    a = square(n, lambda r, c: 0)
    names = {}
    for q, (i, k, l) in enumerate(labels):
        names[i, k, l] = (q, 1)
        if k != l:
            names[i, l, k] = (q, s)

    def pair(left, right, b):
        if left in names and right in names:
            r, sr = names[left]
            c, sc = names[right]
            a[r][c] += (sr * sc) * b

    for i, k, l in product(A, repeat=3):
        x = (i, k, l)
        if x not in names:
            continue
        pair(x, x, 1)
        pair(x, (z, k, l), -4 * tt)
        for p in range(i + 1, 4):
            if p in S:
                b = tt * j[6] if k == i else 1 - tt * H[0][0]
            elif i in S:
                b = tt * j[7]
            else:
                b = tt * j[8 if k == i else 9]
            pair(x, (p, k ^ i ^ p, l), 2 * b)
        if k in T:
            for nu in A:
                g = cov[i, nu][21 + l]
                pair(x, x, -tt * g[21 + l])
                for r in A:
                    pair(x, (z, r, l ^ nu), 4 * tt * g[5 + 4 * k + r])
    for i, p in product(A, repeat=2):
        pair((i, i, h), (p, p, h), -tlambda)
        pair((i, i, h), (z, p, h), -2 * tlambda)
        for l in A:
            pair((z, i, l), (z, p, l), tables[h ^ l][i][p])
    V = square(n, lambda r, c: poly((a[r][c] + a[c][r]) * Q(1, 2)))
    assert V == tr(V) and degree(V) <= 4
    return labels, V


def kernels(h, s, labels):
    if s == -1:
        return [], [], Poly(1)

    def direction(mode):
        u = [1, -1, 0, 0]

        def one(i, k, l):
            if i == 4:
                w = u[k] * u[l]
                return Q(1, 4) * (1 + tt * w) if h in S else w
            if h in S:
                if i == h and k == l == h:
                    return 1
                if mode == 0 and i == h and k == l and k in T:
                    return tt * Q(1, 2)
                if mode == 1 and i == (h ^ 1) and (k, l) == T:
                    return tt * Q(1, 2)
            return 0

        return [poly(one(*label)) for label in labels]

    vectors = [direction(0)] + ([direction(1)] if h in S else [])
    target = [(h, h, h), (h ^ 1, 2, 3)] if h in S else [(4, 0, 0)]
    deleted = [labels.index(label) for label in target]
    projected = [[v[i] for v in vectors] for i in deleted]
    det = (
        projected[0][0]
        if len(deleted) == 1
        else (projected[0][0] * projected[1][1] - projected[1][0] * projected[0][1])
    )
    assert det == (tt * Q(1, 2) if h in S else 1)
    assert all(det(x) > 0 for x in NODES)
    assert all(
        not v[q] for v in vectors for q, (i, k, l) in enumerate(labels) if i in T
    )
    return vectors, deleted, det


def remove(V, deleted):
    keep = [i for i in range(len(V)) if i not in deleted]
    return [[V[i][j] - EPS * (i == j) for j in keep] for i in keep]


def check_positivity(a):
    # Use ordinary rational LDL^T pivots. Also test exact divisibility
    # and pivot signs independently with the paper's integer updates.
    assert a == tr(a)
    n = len(a)
    pivots = []
    b = a
    while b:
        p = b[0][0]
        assert p > 0, (n, len(pivots), p)
        pivots.append(p)
        b = [
            [b[i][j] - b[i][0] * b[0][j] / p for j in range(1, len(b))]
            for i in range(1, len(b))
        ]
    denominator = lcm(*(v.denominator for row in a for v in row))
    b = [[int(v * denominator) for v in row] for row in a]
    d = 1
    for p in pivots:
        lead = b[0][0]
        assert lead > 0 and Q(lead, d * denominator) == p

        def update(i, j, b=b, lead=lead, d=d):
            u, rem = divmod(lead * b[i + 1][j + 1] - b[i + 1][0] * b[0][j + 1], d)
            assert rem == 0
            return u

        b, d = square(len(b) - 1, update), lead
    assert b == []
    return pivots


def bernstein(r, f):
    # Power basis to Bernstein, applied to exact polynomial coefficients.
    return sum(Q(comb(r, m), comb(4, m)) * v for m, v in enumerate(f.c) if m <= r)


def lagrange(j):
    p = Poly(1)
    for i in range(5):
        if i != j:
            p = p * (4 * X - i) * Q(1, j - i)
    return p


def bernstein_tests(reduced, values):
    # Compare (a) direct basis change of complete polynomials,
    # (b) the paper's weighted interpolation from five samples, and
    # (c) complete matrix reconstruction in the power basis.
    n = len(reduced)
    W = []
    basis = []
    for r in range(5):
        wr = square(n, lambda i, k, r=r: bernstein(r, poly(reduced[i][k])))
        weights = [bernstein(r, lagrange(j)) for j in range(5)]
        assert wr == square(
            n, lambda i, k, weights=weights: dot(weights, [a[i][k] for a in values[:5]])
        )
        W.append(wr)
        p = Poly(comb(4, r))
        for i in range(4):
            p *= X if i < r else 1 - X
        basis.append(p)
    assert sum(basis) == 1
    assert reduced == square(n, lambda i, k: dot(basis, [w[i][k] for w in W]))
    return W


def fingerprint(matlist):
    return sha256(repr(matlist).encode("ascii")).hexdigest()


def report_pivots(group, logs):
    # Preserve the exact minimum and all signs without thousands of long integers.
    minval, label, slot = min(
        (p, k, i) for k, entry in logs for i, p in enumerate(entry)
    )
    total = sum(len(entry) for _, entry in logs)
    print(group, len(logs), "matrices,", total, "positive pivots")
    print("  minimum rational LDL pivot", minval, "at", label, "slot", slot)
    print("  SHA256 of exact pivot arrays", fingerprint(logs))
    return total


def main(path):
    if not __debug__:
        raise RuntimeError("Run without -O so all checks execute")
    print(
        "Python",
        python_version(),
        "using rational arithmetic and polynomial identities",
    )
    print(Path(path).name, SHA)
    print("Reconstruction SHA256", sha256(Path(__file__).read_bytes()).hexdigest())
    print("x nodes", " ".join(map(str, NODES)))
    print("t nodes", " ".join(str(tt(x)) for x in NODES))
    j, d, H = decode(frac_inputs(path))
    cov, c = moments(d, H)
    tables = shifted_tables(j, d, c)
    gram_logs, control_logs, sample_logs = [], [], []
    for x in NODES:
        for (b, r), g in d.items():
            tested = check_positivity(remove(at(g, x), []))
            if x in (0, 1):
                gram_logs.append(((x, b, r), tested))
        assert [at(g, x) for g in d.values()] == [
            square(
                len(g),
                lambda i, k, x=x, g=g: (
                    (1 - x) * poly(g[i][k])(0) + x * poly(g[i][k])(1)
                ),
            )
            for g in d.values()
        ]
    assert report_pivots("Gram endpoints minus 1/10^6 I", gram_logs) == 78
    checks = 0
    for h, s in product(A, [1, -1]):
        labels, V = form(h, s, j, H, cov, tables)
        vectors, deleted, det = kernels(h, s, labels)
        reduced = remove(V, deleted)
        expected = {(True, 1): 12, (True, -1): 7, (False, 1): 14, (False, -1): 9}
        assert len(reduced) == expected[h in S, s]
        assert len(deleted) == len(vectors) == len(V) - len(reduced)
        for u in vectors:
            assert all(not dot(row, u) for row in V)
        node_values = []
        for x in NODES:
            numeric = at(V, x)
            for u in vectors:
                uv = [entry(x) for entry in u]
                assert all(not dot(row, uv) for row in numeric)
                checks += 1
            v = remove(numeric, deleted)
            assert v == at(reduced, x)
            sample_logs.append(((h, s, x), check_positivity(v)))
            node_values.append(v)
        W = bernstein_tests(reduced, node_values)
        for r, w in enumerate(W):
            control_logs.append(((h, s, r), check_positivity(w)))
        print(
            f"h={h} sigma={s:+d} degree={degree(V)} order={len(V)} "
            f"nullity={len(vectors)} reduced={len(reduced)}"
        )
        print(
            "  deleted labels:",
            [labels[idx] for idx in deleted],
            "projection determinant (low to high powers):",
            det,
        )
        print("  SHA256 of the 5 reduced, shifted Bernstein matrices", fingerprint(W))
    assert checks == 36
    print(
        checks, "kernel-vector tests at nodes and 6 exact polynomial identities passed"
    )
    assert report_pivots("Reduced node matrices minus 1/10^6 I", sample_logs) == 504
    assert report_pivots("Bernstein matrices after 1/10^6 I shift", control_logs) == 420
    print("PASS. Printed orders and pivot counts agree. Label (4,k,l) denotes Z[k,l].")


if __name__ == "__main__":
    main(argv[1] if len(argv) > 1 else PAPER)
