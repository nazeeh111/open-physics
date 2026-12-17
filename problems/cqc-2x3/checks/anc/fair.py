"""Two exact qutrit covariance certificates. Run with Python 3.10 or later."""

from itertools import product
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Sparse polynomials in independent formal symbols, including conjugates.
# Variable order is r, s, t, u, v, u*, v*, a0, a1, a2, c, c*.
star = (0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10)
weight = (0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 1, 2)


def add(*terms):
    out = {}
    for poly in terms:
        for key, value in poly.items():
            out[key] = out.get(key, 0) + value
    return {k: v for k, v in out.items() if v}


def mul(*factors):
    out = {(): 1}
    for term in factors:
        if isinstance(term, int):
            out = {k: term * v for k, v in out.items() if term * v}
            continue
        ans = {}
        for i, a in out.items():
            for j, b in term.items():
                key = tuple(sorted(i + j))
                ans[key] = ans.get(key, 0) + a * b
        out = ans
    return {k: v for k, v in out.items() if v}


def conj(poly):
    return {tuple(sorted(star[i] for i in k)): v for k, v in poly.items()}


D = range(3)
pairs = list(product(D, repeat=2))


def trace(*matrices):
    n = len(matrices)
    return add(*(
        mul(*(a[i[h]][i[(h + 1) % n]] for h, a in enumerate(matrices)))
        for i in product(D, repeat=n)
    ))


def positive(a):
    # Equal rows and columns can be identified by a congruence.
    keep = []
    for i, row in enumerate(a):
        if not any(row == a[j] for j in keep):
            keep.append(i)
    b = [[a[i][j] for j in keep] for i in keep]
    last = 1
    for i in range(len(b)):
        pivot = b[i][i]
        require(pivot > 0, "nonpositive pivot")
        for j in range(i + 1, len(b)):
            for k in range(i + 1, len(b)):
                q, r = divmod(pivot * b[j][k] - b[j][i] * b[i][k], last)
                require(r == 0, "inexact division")
                b[j][k] = q
        last = pivot
    return len(keep)


def indices(upper, branch, sector):
    # Branch -1 uses the matrix weight T, the others a scalar weight.
    for d in (D if branch < 0 else (0,)):
        for p in range(7):
            for x in range(8 if upper else 7, 12):
                if upper:
                    if x < 10 and p < 3:
                        continue
                elif x in (8, 9) and d != x - 7 and p < 3 and p != x - 7:
                    continue
                if (d - weight[p] - weight[x]) % 3 == sector:
                    yield d, p, x


def read(lines, n):
    require(int(next(lines)) == n, "wrong size")
    a = [[0] * n for _ in range(n)]
    for i in range(n):
        row = list(map(int, next(lines).split()))
        require(len(row) == i + 1, "bad triangle")
        for j, val in enumerate(row):
            a[i][j] = a[j][i] = val
    return a


def verify(upper):
    name = "upper" if upper else "lower"
    lines = iter(Path(__file__).with_name(name + ".txt").read_text().splitlines())
    den = int(next(lines))
    require(den > 0, "nonpositive denominator")
    z = [{(i,): 1} for i in range(12)]
    if upper:
        z[7] = {}
    r, s, t, u, v = z[:5]
    w = mul(-1, add(u, v))
    T = [[r, u, conj(w)], [conj(u), s, v], [w, conj(v), t]]
    n = add(r, s, t)
    A = [[z[7 + i] if i == j else {} for j in D] for i in D]
    C = [[{} if i == j else z[9 + (j - i) % 3] for j in D] for i in D]
    H = [[add(A[i][j], C[i][j]) for j in D] for i in D]
    K = [[{} for _ in D] for _ in D]  # denominator times the skew matrix
    rhs = {}
    ranks = []
    for branch in range(-1, 3 if upper else 1):
        for sector in D:
            rows = list(indices(upper, branch, sector))
            g = read(lines, len(rows) + int(branch < 0))
            ranks.append(positive(g))
            if branch < 0:
                require(g[-1][-1] == den, "wrong last diagonal")
                for i, (d, p, x) in enumerate(rows):
                    K[sector][d] = add(K[sector][d], mul(g[i][-1], z[p], z[x]))
            for i, (d, p, x) in enumerate(rows):
                for j, (f, q, y) in enumerate(rows):
                    if branch < 0:
                        weight25 = mul(25, T[d][f])
                    elif upper:
                        weight25 = add(mul(17, n), mul(-25, z[branch]))
                    else:
                        weight25 = add(mul(25, r), mul(-17, n))
                    rhs = add(rhs, mul(
                        g[i][j], weight25, z[p], z[x], conj(z[q]), conj(z[y])
                    ))
    require(next(lines, None) is None, "trailing data")
    for i, j in pairs:
        require(not add(K[i][j], conj(K[j][i])), "skew identity")
    B = C if upper else A
    lhs = add(
        mul(270 * den, n, n, trace(T, B, B)),
        mul(-75 * den, n, n, add(trace(T, A, C), trace(T, C, A))),
        mul(25, n, add(trace(T, K, H), mul(-1, trace(T, H, K)))),
    )
    require(lhs == rhs, "coefficient mismatch")
    print(name, "verified", len(lhs), "monomials, ranks", *ranks)


if __name__ == "__main__":
    verify(True)
    verify(False)
