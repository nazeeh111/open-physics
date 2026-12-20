"""Integer certificates for a polynomial on two qutrit observables."""

import json
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import isqrt


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def positive(M, den, prec=72):
    """Construct an integer triangular factor whose symmetric residual is strictly diagonally dominant."""
    n = len(M)
    power = 1 << prec
    reserve = max(1, den * power // (10**9))
    rows = [[] for _ in range(n)]
    margin = [0] * n
    diag = [0] * n
    for i in range(n):
        u = rows[i]
        w = int(M[i][i]) * power - sum(t * t for t in u)
        if w < reserve:
            raise ValueError(("bad pivot", i, w, reserve))
        p = isqrt(w - reserve)
        if p == 0:
            raise ValueError(("null pivot", i))
        diag[i] = w - p * p
        for j in range(i + 1, n):
            v = rows[j]
            q, r = divmod(int(M[i][j]) * power - sum(a * b for a, b in zip(u, v)), p)
            margin[i] += r
            margin[j] += r
            v.append(q)
        u.append(p)
    gap = min(a - b for a, b in zip(diag, margin))
    if gap <= 0:
        raise ValueError(("residual", gap))
    return gap


# W_i W_j carries the phase omega^(2*(b c-a d)), i=b+3a and j=d+3c.
# H uses labels 0,...,8. Labels 9,...,14 are the coefficients of 16 K/sqrt(3).
def freq(t):
    return t if t < 9 else t - 6


def plus(*args):
    return sum(i % 3 for i in args) % 3 + 3 * (sum(i // 3 for i in args) % 3)


def neg(i):
    return (-i) % 3 + 3 * ((-(i // 3)) % 3)


def conj(i):
    return neg(freq(i)) + (6 if i >= 9 else 0)


def phase(i, j):
    return (2 * ((i % 3) * (j // 3) - (i // 3) * (j % 3))) % 3


def co(i, j):
    return (2, -1, -1)[phase(i, j)]


def si(i, j):
    return (0, 1, -1)[phase(i, j)]


D = range(9)
L = range(9, 15)
M = range(4)
cx = (0, 0, 1, 2)
cy = (0, 0, 3, 6)
inv = (0, 1, 3, 2)
P = tuple(combinations_with_replacement(D, 2)) + tuple(product(D, L))


def rows():
    z = [[] for i in D]
    for i, j in P:
        for a, b in product(M, M):
            if j >= 9 or a or b:
                z[plus(i, freq(j), cx[a], cy[b])].append((i, j, a, b))
    require(all(len(x) == 171 for x in z), "row convention")
    return z


def perms():
    for s, t in product((1, -1), repeat=2):
        z = tuple(
            (s * freq(k)) % 3 + 3 * ((t * (freq(k) // 3)) % 3) + (6 if k >= 9 else 0)
            for k in range(15)
        )
        yield z, (inv if s < 0 else M), (inv if t < 0 else M), s * t


permutations = list(perms())


@cache
def canon(key):
    a, b, c, d, i, j, k, l = key
    lo = None
    sign = 1
    for z, r, s, u in permutations:
        word = (
            *sorted((z[a], z[b], z[c], z[d])),
            *sorted((r[i], r[j])),
            *sorted((s[k], s[l])),
        )
        v = u if c < 9 <= d else 1
        if lo is None or word < lo:
            lo = word
            sign = v
        elif word == lo and sign != v:
            sign = 0
    return lo, sign


def integer(x):
    v = int(x)
    require(v == x, "nonintegral")
    return v


def add(out, v, w, x, y):
    if not v:
        return
    r, s = canon((*sorted(w), *sorted(x), *sorted(y)))
    if s:
        out[r] += s * v


def features():
    # Each entry gives 64 times the Fourier coefficient. Factors sqrt(3)
    # are suppressed from D, [H,Y]/(2i), [J,Y]/(2i) and K.
    out = [[[] for w in D] for _ in range(7)]
    for i in range(15):
        t = freq(i)
        if i >= 9:
            out[6][t].append((i, 0, 0, 4))
        else:
            for b in range(1, 4):
                v = cy[b]
                w = plus(t, v)
                out[2][w].append((i, 0, b, 32 * co(t, v)))
                out[3][w].append((i, 0, b, 32 * si(t, v)))
        for a in range(1, 4):
            f = cx[a]
            k = plus(t, f)
            if i < 9:
                j = 32 * co(t, f)
                d = 32 * si(t, f)
            else:
                j = -6 * si(t, f)
                d = 2 * co(t, f)
            out[0][k].append((i, a, 0, j))
            out[1][k].append((i, a, 0, d))
            for b in range(1, 4):
                v = cy[b]
                w = plus(k, v)
                out[4][w].append((i, a, b, j * co(k, v) // 2))
                out[5][w].append((i, a, b, j * si(k, v) // 2))
    return out


def target(out, S, f, code):
    params = {
        "a": [
            "1.375",
            "12.075",
            ".72",
            ".027",
            "9.93",
            ".024",
            ".004",
            "172",
            ".095",
            "1.2",
            "1.2",
        ],
        "b": [
            "1.352",
            "10.95",
            ".76",
            ".034",
            "9.2",
            ".032",
            ".005",
            "141",
            ".107",
            "1.1",
            "1.1",
        ],
        "c": [
            "1.309",
            "9.56",
            ".765",
            ".044",
            "8.28",
            ".04",
            ".006",
            "105",
            ".124",
            "1",
            "1",
        ],
    }
    beta, k, h, j, e, r, s, e0, mu, dx, dy = map(F, params[code])
    p = [1, 3 * (e + e0 * mu**2), 1, 6 * k, 1 + s, 6 * j, 3 * e0]
    prod = [(i, i, a) for i, a in enumerate(p)]
    prod.extend(
        [
            (0, 2, 2 * (1 + beta)),
            (0, 4, 2),
            (2, 4, 2 * (1 - r)),
            (3, 5, 12 * h),
            (1, 6, 6 * e0 * mu),
        ]
    )
    mul = [dx, dx, dy, dy, dx * dy, dx * dy, 1]
    for i, j, g in prod:
        w = integer(S * F(g, 64**2) * mul[i] * mul[j])
        for t in D:
            for k, a, b, x in f[i][t]:
                if x:
                    for l, c, d, y in f[j][neg(t)]:
                        if y:
                            for u in D:
                                add(out, w * x * y, (k, l, u, neg(u)), (a, c), (b, d))


def center(out, cs, S, f):
    # tr(H J + K D) is the column centering condition.
    z = []
    for t in D:
        for k, p, q, v in f[0][neg(t)]:
            if v:
                z.append((t, k, p, v * 16))
        if t >= 3:
            for k, p, q, v in f[1][neg(t)]:
                if v:
                    z.append((t + 6, k, p, 3 * v))
    l = 0
    for i, j in combinations_with_replacement(D, 2):
        for p in M:
            for q, r in combinations_with_replacement(M, 2):
                if not (p or q or r) or plus(i, j, cx[p], cy[q], cy[r]):
                    continue
                val = cs[l]
                l += 1
                if val:
                    for a, b, u, v in z:
                        add(out, -val * v * S, (i, j, a, b), (p, u), (q, r))
    require(len(cs) == l, "center length")


def expand(form, n, den):
    basis, x = form
    m = len(basis)
    require(len(x) == m, "Gram size")
    a = [[0] * m for i in range(m)]
    for i, r in enumerate(x):
        require(len(r) == m - i and all(type(t) == int for t in r), "Gram type")
        for j, v in enumerate(r, i):
            a[i][j] = a[j][i] = v
    positive(a, den)
    g = [[0] * n for i in range(n)]
    for i, r in enumerate(basis):
        for k, t in r:
            require(type(k) == type(t) == int and 0 <= k < n, "basis")
        for j, s in enumerate(basis):
            if a[i][j]:
                for k, t in r:
                    for l, w in s:
                        g[k][l] += a[i][j] * t * w
    return g


def base(out, gram, z, weight):
    for i, (k, l, a, b) in enumerate(z):
        h = conj(k), conj(l)
        for j, (u, v, c, d) in enumerate(z):
            add(out, -weight * gram[i][j], (*h, u, v), (inv[a], c), (inv[b], d))


def local(out, gram, rows, axis, b, S):
    mark = lambda k: b + 3 * k if axis else 3 * b + k
    L = [(*x, k) for k in range(3) for x in rows[mark(k)] if not x[axis + 2]]
    require(len(L) == 117, "local size")
    # Coefficients of the scalar interval factor times 10000.
    # The phase picks out exactly the terms whose total charge vanishes.
    c = [[18772, 0, -1300], [13500, -4600, -4000]][axis]
    terms = [[] for _ in range(3)]
    for p, q in combinations_with_replacement(M, 2):
        d = (p > 0) + (q > 0)
        t = c[d] * (2 if d == 2 and p != q else 1)
        if t:
            terms[(-(cx[p] + cx[q])) % 3].append((p, q, t))
    for i, (k, l, a, d, g) in enumerate(L):
        for j, (v, w, u, t, f) in enumerate(L):
            val = -gram[i][j] * S
            if not val:
                continue
            word = (conj(k), conj(l), v, w)
            for p, q, m in terms[(f - g) % 3]:
                if axis:
                    add(out, val * m, word, (inv[a], u), (p, q))
                else:
                    add(out, val * m, word, (p, q), (inv[d], t))


def verify(path, code):
    with open(path) as source:
        data = json.load(source)
    den = data["den"]
    require(type(den) == int and den > 0, "denominator")
    cs = data["center"]
    require(all(type(x) == int for x in cs), "center")
    z = rows()
    f = features()
    out = defaultdict(int)
    scale = 1024 * 10000
    target(out, den * scale, f, code)
    center(out, cs, 10000, f)
    forms = data["forms"]
    require(len(forms) == 10, "forms")
    for i, (w, m) in enumerate([(0, 1), (1, 2), (3, 2), (4, 4)]):
        base(out, expand(forms[i], 171, den), z[w], scale * m)
    for k in range(6):
        local(out, expand(forms[4 + k], 117, den), z, k // 3, k % 3, 1024)
    bad = {k: v for k, v in out.items() if v}
    print(
        path,
        "Gram blocks checked",
        len(forms),
        "coefficient orbits",
        len(out),
        "discrepancies",
        len(bad),
    )
    require(not bad, list(bad.items())[:5])


if __name__ == "__main__":
    verify("first.json", "c")
    verify("middle.json", "b")
    verify("small.json", "a")
