"""Exact qutrit polynomial identities for the three comparison tests.

There are no floating point inputs. A single integer vector defines
both the polynomial verified here and the one sent to the C++ checker.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement as pairs, product
from math import isqrt
from pathlib import Path
import gzip
import json

MESH = 100_000_000
HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def whole(x):
    require(isinstance(x, F) or type(x) == int, "unexpected coefficient type")
    require(int(x) == x, "denominator did not clear")
    return int(x)


def read_file(path):
    def fields(seq):
        result = dict(seq)
        require(len(result) == len(seq), "duplicate key")
        return result

    def reject(x):
        raise ValueError(f"expected only integers, got {x}")

    with gzip.open(path, "rt", encoding="ascii") as stream:
        return json.load(stream, object_pairs_hook=fields, parse_float=reject, parse_constant=reject)


def positive(H, denominator):
    """Construct L with 2^80 H - L L^t strictly diagonally dominant and positive."""
    n = len(H)
    unit = 2**80
    reserve = max(1, unit * denominator // 10**12)
    L = [[] for _ in H]
    margins = [0] * n
    for i, row in enumerate(H):
        pivot = row[i] * unit - sum(v * v for v in L[i])
        require(pivot > reserve, "nonpositive pivot")
        p = isqrt(pivot - reserve)
        margins[i] += pivot - p * p
        for j in range(i + 1, n):
            a = row[j] * unit - sum(v * w for v, w in zip(L[i], L[j]))
            q, r = divmod(a, p)
            L[j].append(q)
            margins[i] -= r
            margins[j] -= r
        L[i].append(p)
    require(min(margins) > 0, "triangular residual")


def recover(form, n, denominator):
    """Verify H and return L^t H L, without dividing by the file denominator."""
    basis, triangle = form
    m = len(basis)
    require(0 < m <= n and len(triangle) == m, "basis dimension")
    H = [[0] * m for _ in basis]
    for i, row in enumerate(triangle):
        require(len(row) == m - i and all(type(v) == int for v in row), "triangle")
        for j, v in enumerate(row, i):
            H[i][j] = H[j][i] = v
    positive(H, denominator)
    for row in basis:
        for i, v in row:
            require(type(i) == type(v) == int and 0 <= i < n, "basis entry")
    A = [[0] * n for _ in range(n)]
    for h, left in zip(H, basis):
        for v, right in zip(h, basis):
            if v:
                for i, a in left:
                    for j, b in right:
                        A[i][j] += a * v * b
    return A


# Weyl indices are pairs (b,a) written as b+3a. Letters for the two
# observables are 0,1,2 and 3,4,5, with distinct copies of the constant.
indices = range(9)
letters = range(6)
weights = (0, 1, 2, 0, 3, 6)
conjugate = (0, 2, 1, 3, 5, 4)


def plus(*v):
    return sum(i % 3 for i in v) % 3 + 3 * (sum(i // 3 for i in v) % 3)


def neg(i):
    return (-i) % 3 + 3 * ((-(i // 3)) % 3)


def index(i, j, labels):
    return plus(i, j, *(weights[k] for k in labels))


def cosine(order):
    """Twice the real part of the normalized trace of an ordered product."""
    a = b = power = 0
    for i in order:
        c, d = divmod(i, 3)
        power += 2 * (b * c - a * d)
        a += c
        b += d
    require(a % 3 == b % 3 == 0, "nonzero index")
    return 2 if power % 3 == 0 else -1


def transform(h, k):
    return (tuple((i*h) % 3 + 3*((i//3)*k % 3) for i in indices),
            tuple((i*h) % 3 for i in range(3)) + tuple(3+(i*k) % 3 for i in range(3)))


group = [transform(i, j) for i, j in product((1, -1), repeat=2)]


@cache
def orbit(t, s):
    return min((tuple(sorted(p[i] for i in t)), tuple(sorted(q[i] for i in s)))
               for p, q in group)


def key(ts, ss):
    return orbit(tuple(sorted(ts)), tuple(sorted(ss)))


@cache
def columns(bounded):
    """Group by total index, retaining at most one U in the unbounded case."""
    rows = [[] for _ in indices]
    for n in (1, 2):
        for w in pairs(letters, n):
            if not bounded and n == 2 and w[1] < 3:
                continue
            for i, j in pairs(indices, 2):
                rows[index(i, j, w)].append((i, j, w))
    require(all(len(r) == (135 if bounded else 105) for r in rows), "column length")
    return rows


@cache
def zero_terms(bounded):
    result = {}
    for axis in (0, 1):
        for n in (1, 2, 3):
            for w in pairs(letters, n):
                if not bounded and sum(q < 3 for q in w) + (axis == 0) > 2:
                    continue
                for a, b in pairs(indices, 2):
                    if index(a, b, w):
                        continue
                    terms = defaultdict(int)
                    for c in indices:
                        for j in range(3 * axis, 3 * axis + 3):
                            k = weights[j]
                            d = neg(plus(c, k))
                            terms[key((a, b, c, d), (*w, j))] += cosine((c, d, k))
                    entry = tuple(sorted((k, v) for k, v in terms.items() if v))
                    result[entry] = None
    require(len(result) == (362 if bounded else 264), "centering count")
    return tuple(result)


def product_key(x, y, factor=()):
    i, j, left = x
    k, l, right = y
    return key((neg(i), neg(j), k, l), tuple(conjugate[v] for v in left) + right + factor)


@cache
def ordinary(bounded, i):
    rows = columns(bounded)[i]
    return [[product_key(x, y) for y in rows] for x in rows]


@cache
def constraint(axis, b):
    # Positions retain the component of the label along this axis.
    # Averaging over Weyl conjugations sets all terms of nonzero index to zero.
    rows = [(x, t) for t in range(3)
            for x in columns(True)[b + 3*t if axis else t + 3*b] if len(x[2]) == 1]
    require(len(rows) == 90, "localizing column length")
    terms = [[] for _ in range(3)]
    for n in (0, 1, 2):
        for ss in product(range(3*axis, 3*axis+3), repeat=n):
            terms[sum(ss) % 3].append(ss)
    return [[[(len(q), product_key(x, y, q)) for q in terms[(t-r) % 3]]
             for y, r in rows] for x, t in rows]


@cache
def trace(order, separate):
    """Twice the real trace times tr(T^2) and optionally times tr(U^2).
    The scales for the two letters are supplied by the caller.
    """
    sets = {"T": indices, "U": range(3), "V": range(3, 6)}
    require(order.startswith("T") and order.count("T") == 2, "word")
    out = defaultdict(int)
    tail = order[1:]
    for values in product(*(sets[k] for k in tail)):
        v = [x if k == "T" else weights[x] for x, k in zip(values, tail)]
        left = neg(plus(*v))
        other = values[tail.index("T")]
        scores = tuple(x for k, x in zip(tail, values) if k != "T")
        c = cosine([left] + v)
        for i in indices:
            prefix = (i, neg(i), left, other)
            if separate:
                for j in range(3):
                    out[key(prefix, scores + (j, conjugate[j]))] += c
            else:
                out[key(prefix, scores)] += c
    return [(k, v) for k, v in out.items() if v]


def positions(bounded):
    if bounded:
        N = [(0,0),(1,1),(0,1),(0,2),(1,3),(2,2),(3,3),(0,4),(1,4),(4,4)]
        D = list(pairs(range(5), 2)) + list(product((0,1), (5,6)))
    else:
        N = [(0,0),(1,1),(0,1),(1,3),(3,3),(0,4),(1,4),(4,4)]
        D = [(0,0),(0,1),(0,3),(0,4),(1,1),(1,2),(1,3),
             (1,4),(3,3),(3,4),(4,4),(0,6),(1,5),(1,6)]
    return N, D


def target(out, bounded, entries, alpha, beta, multiple):
    """Expand <S_N> - Gamma_D + theta tr(U^2) I(V) before any averaging."""
    N, D = positions(bounded)
    C = ("UV", "VU")
    words = [("U",), ("V",), ("UU",), ("VV",), C,
             tuple(y for x in C for y in ("U"+x, x+"U")),
             tuple(y for x in C for y in ("V"+x, x+"V"))]
    terms = defaultdict(F)
    for n, (i, j) in enumerate(N + D):
        a = F((1 if i == j else 2) * entries[n], len(words[i]) * len(words[j]))
        for left, right in product(words[i], words[j]):
            if n < len(N):
                terms["TT"+left+right, False] += a
            else:
                terms["TT"+left+right, False] -= a / 3
                terms["T"+left+"T"+right, False] -= 2 * a / 3
    if not bounded:
        terms["TTVV", True] += entries[-1]
        terms["TVTV", True] -= entries[-1]
    for (word, flag), q in terms.items():
        if q:
            scale = alpha**(word.count("U") + 2*flag) * beta**word.count("V")
            m = whole(multiple * scale * q / 2)
            for k, v in trace(word, flag):
                out[k] += m * v


def verify(data):
    """Check one witness. Return the exact integer header for an interval test."""
    require(set(data) == {"id","bounds","scales","common","coefficients","den","center","forms"},
            "unrecognized Gram format")
    name = data["id"]
    require(len(name) == 3 and name[0] in "BUTH" and name[1:].isdigit(), "identity name")
    bounded = name[0] == "B"
    bounds = data["bounds"]
    scales = data["scales"]
    den = data["den"]
    common = data["common"]
    v = data["coefficients"]
    require(all(type(t) == int for t in [*bounds,*scales,den,common,*v]), "integer data")
    require(len(bounds) == (3 if bounded else 2 if name[0] == "H" else 1) and all(0 <= t < MESH for t in bounds), "bounds")
    require(len(v) == (29 if bounded else 23), "target length")
    if name[0] == "T":
        require(v[13] == v[20] == 0, "tail coordinates")
    require(den > 0 and common > 0 and all(t > 0 for t in scales), "denominators and scales")
    alpha, beta, weight = (F(t, MESH) for t in scales)
    unit = 192 * common * MESH**4
    out = defaultdict(int)
    target(out, bounded, v, alpha, beta, F(unit * den, common))

    zero = zero_terms(bounded)
    require(len(zero) == len(data["center"]), "center size")
    for col, value in zip(zero, data["center"]):
        require(type(value) == int, "center numerator")
        for k, coeff in col:
            out[k] -= value * (unit // 2) * coeff

    forms = data["forms"]
    require(len(forms) == (10 if bounded else 7), "Gram count")
    for f, i, w in zip(forms[:4], [0,1,3,4], [1,2,2,4]):
        keys = ordinary(bounded, i)
        A = recover(f, len(keys), den)
        for row, kk in zip(A, keys):
            for a, k in zip(row, kk):
                if a:
                    out[k] -= w * unit * a

    for j, form in enumerate(forms[4:]):
        axis = (j // 3) if bounded else 1
        if bounded:
            t, e = F(bounds[axis], MESH), F(bounds[2], MESH)
        elif name[0] == "H":
            t, e = F(bounds[0], MESH), F(bounds[1], MESH)
        else:
            t, e = F(bounds[0], MESH), 0
        lo, hi = -1-t-e, 1-t+e
        scale = [alpha, beta][axis]
        coeff = [whole(unit * weight * q) for q in (-lo*hi, (hi+lo)*scale, -scale**2)]
        A = recover(form, 90, den)
        for row, kk in zip(A, constraint(axis, j % 3)):
            for a, entry in zip(row, kk):
                if a:
                    for degree, k in entry:
                        out[k] -= a * coeff[degree]

    bad = [(k, t) for k, t in out.items() if t]
    require(not bad, (name, "coefficient discrepancy", bad[:2]))
    require(len(out) == (3419 if bounded else 2487), (name, "orbit count", len(out)))
    return [name, *bounds, common, *v], len(forms), len(out)


def catalogue(directory=HERE / "grams", names=None):
    paths = sorted(directory.glob("*.gz"))
    require(paths, "no Gram witnesses")
    headers = {}
    matrices = orbits = 0
    for path in paths:
        if names is not None and path.stem not in names:
            continue
        head, blocks, count = verify(read_file(path))
        require(head[0] == path.stem, "identifier mismatch")
        headers[path.stem] = head
        print(path.stem, blocks, "positive matrices,", count, "coefficient groups", flush=True)
        matrices += blocks
        orbits += count
    require(headers and (names is None or set(headers) == set(names)), "missing Gram witnesses")
    print(len(headers), "identities,", matrices, "positive matrices,", orbits, "coefficient groups",
          flush=True)
    return headers


if __name__ == "__main__":
    catalogue()
