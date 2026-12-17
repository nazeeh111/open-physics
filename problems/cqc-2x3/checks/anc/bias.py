"""A large outcome in either qutrit basis. No uniform marginal is required."""

from itertools import product
from pathlib import Path

from fair import D, add, mul, positive, read, require, trace


# r,s,t,u,v,w,u*,v*,w*,a0,a1,a2,c,c*
star = (0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11, 13, 12)
weights = (0, 0, 0, 1, 1, 1, 2, 2, 2, 0, 0, 0, 1, 2)


def conj(poly):
    return {tuple(sorted(star[i] for i in k)): v for k, v in poly.items()}


def indices(scalar, sector):
    for d in ((0,) if scalar else D):
        for p in range(9):
            for x in range(9, 14):
                if x in (10, 11):
                    j = x - 9
                    if p < 3 and d != j and p != j:
                        continue
                    if p >= 3 and j not in (p % 3, (p + 1) % 3):
                        continue
                if (d - weights[p] - weights[x]) % 3 == sector:
                    yield d, p, x


def verify():
    lines = iter(Path(__file__).with_name("bias.txt").read_text().splitlines())
    den = int(next(lines))
    require(den > 0, "nonpositive denominator")
    z = [{(i,): 1} for i in range(14)]
    r, s, t, u, v, w = z[:6]
    T = [[r, u, conj(w)], [conj(u), s, v], [w, conj(v), t]]
    n = add(r, s, t)
    A = [[z[9 + i] if i == j else {} for j in D] for i in D]
    C = [[{} if i == j else z[11 + (j - i) % 3] for j in D] for i in D]
    H = [[add(A[i][j], C[i][j]) for j in D] for i in D]
    K = [[{} for _ in D] for _ in D]  # denominator times Y
    rhs = {}
    ranks = []
    for scalar, h in product((False, True), D):
        rows = list(indices(scalar, h))
        g = read(lines, len(rows) + int(not scalar))
        ranks.append(positive(g))
        if not scalar:
            require(g[-1][-1] == den, "wrong last diagonal")
            for i, (d, p, x) in enumerate(rows):
                K[h][d] = add(K[h][d], mul(g[i][-1], z[p], z[x]))
        for i, (d, p, x) in enumerate(rows):
            for j, (f, q, y) in enumerate(rows):
                a = add(mul(100, r), mul(-70, n)) if scalar else mul(100, T[d][f])
                term = mul(g[i][j], a, z[p], z[x], conj(z[q]), conj(z[y]))
                rhs = add(rhs, term)
    require(next(lines, None) is None, "extra data")
    for i, j in product(D, repeat=2):
        require(not add(K[i][j], conj(K[j][i])), "skew identity")
    lhs = add(
        mul(1101 * den, n, n, trace(T, A, A)),
        mul(-300 * den, n, n, add(trace(T, A, C), trace(T, C, A))),
        mul(600 * den, n, trace(T, A), trace(T, C)),
        mul(100, n, add(trace(T, K, H), mul(-1, trace(T, H, K)))),
    )
    require(lhs == rhs, "coefficient mismatch")
    print("Verified", len(lhs), "monomials, ranks", *ranks)


if __name__ == "__main__":
    verify()
