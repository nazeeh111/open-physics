#!/usr/bin/env python3
"""Check the 26-variable inequality for perturbed measurements. Python 3.10+.

All coordinates are rational after scaling the two diagonal directions.
The parameter is interpolated in degree four. Positive leading minors
of the five Bernstein matrices certify the entire interval.
"""

from fractions import Fraction as F
from math import comb, isqrt, lcm


def check(condition):
    if not condition:
        raise ArithmeticError("failed certificate condition")


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def mul(c, x):
    return tuple(c * a for a in x)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def outer(a, b):
    return tuple(i * j for i in a for j in b)


def times(m, n):
    return tuple(dot(m[i:i + 3], n[j::3]) for i in (0, 3, 6) for j in range(3))


# Slots 0,1,2 for X. Slots 3,4,5 for Y. Entries in the a,b,c basis.
V = ((1, 1, 0), (1, -1, 0), (0, 0, 1),
     (1, 0, -1), (1, 0, 1), (0, 1, 0))
H = tuple(dot(v, v) for v in V)
COL = (0, 1, 0, 2, 3, 2)
Z = (0,) * 9
I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
E = tuple(mul(F(1, 2), outer(V[i], V[i])) for i in (0, 1, 3, 4))
PAIRS = tuple((i, j) for i in range(6) for j in range(6)
              if i // 3 == j // 3 and COL[i] != COL[j])
ROWS = tuple((i, k) for i in range(6) for k in range(3))
SIZE = len(PAIRS) + len(ROWS)
check(SIZE == 26)
PENALTY = F(1, 1000)
LEFT, RIGHT = F(3, 8), F(39, 100)


def energy(x, y):
    return sum(dot(a, b) for a, b in zip(x, y, strict=True))


def operator(z, t):
    """Polarization of the cost on the four active labels."""
    lam = (2 - t - t * t) / 4
    result = []
    for p, a in enumerate(z):
        y = add(z[(p & 2) ^ 2], z[((p & 2) ^ 2) + 1])
        b = add(times(E[p], a), times(a, E[p]))
        result.append(add(add(a, mul(-t, y)), mul(-lam, b)))
    return result


def direction(x, i, j):
    m = outer(V[i], V[j])
    return [times(m, a) if p // 2 == i // 3 else Z for p, a in enumerate(x)]


def price_entries():
    """Weights listed as a rational times sqrt(2)^parity."""
    for p, sign in ((0, 1), (3, -1)):
        q = 3 - p
        for i, j in ((q + 1, q + 2), (q + 2, q + 1)):
            yield p, p + 1, i, j, F(-sign, 24), 1
        yield p + 1, p + 2, p + 1, p + 2, F(-3, 8), 0
        yield p + 1, p + 2, q, q + 1, F(-sign, 32), 1
        yield p + 1, p + 2, q + 1, q, F(sign, 32), 1


def matrix(t):
    t = F(t)
    zero = [Z] * 4
    x = list(E)
    for j in (2, 5):
        x[COL[j]] = add(x[COL[j]], mul(t, outer(V[j], V[j])))
    g = operator(x, t)
    u, w, c, norm = [], [], [], []
    for i, j in PAIRS:
        u.append(direction(x, i, j))
        w.append(direction(g, i, j))
        c.append(zero)
        norm.append(H[i] * H[j])
    for i, k in ROWS:
        a = zero.copy()
        a[COL[i]] = outer(V[i], I[k])
        u.append(zero)
        w.append(zero)
        c.append(a)
        norm.append(H[i])
    d = [[add(a, b) for a, b in zip(v, h)] for v, h in zip(u, c)]
    bd = [operator(v, t) for v in d]
    cx = [energy(a, x) for a in c]
    ran = range(SIZE)
    m = [[energy(d[i], bd[j]) + cx[i] * cx[j] for j in ran] for i in ran]
    for i in ran:
        m[i][i] -= PENALTY * norm[i]
        for j in ran:
            y = F(energy(w[i], u[j]), 2) + energy(w[i], c[j])
            m[i][j] -= y
            m[j][i] -= y

    def couple(i, j, weight):
        m[i][j] += weight
        m[j][i] += weight

    def row(i, k):
        return len(PAIRS) + ROWS.index((i, k))

    for p in (0, 3):
        for k in range(3):
            couple(row(p, k), row(p + 1, k), t * (1 - t))
    for a, b, i, j, weight, parity in price_entries():
        for l, r, y, z, sign in ((a, b, i, j, 1), (b, a, j, i, -1)):
            # sqrt(h_l h_r h_y / h_z) times the radical in the price
            n = (2 ** parity) * H[l] * H[r] * H[y] * H[z]
            check(isqrt(n) ** 2 == n)
            wgt = sign * weight * F(isqrt(n), H[z]) * (t if H[z] == 1 else 1)
            for k in range(3):
                couple(PAIRS.index((l, r)), row(y, k), wgt * V[z][k])
    check(all(m[i][j] == m[j][i] for i in ran for j in ran))
    return m

def interpolate(i):
    c = [F(1)]
    for j in range(5):
        if i != j:
            a, b = (LEFT - j) / (i - j), (RIGHT - j) / (i - j)
            c = add(mul(a, c) + (0,), (0,) + mul(b, c))
    return tuple(x / comb(4, h) for h, x in enumerate(c))


def positive(m, h):
    scale = lcm(*(x.denominator for row in m for x in row))
    g = [[int(x * scale) for x in row] for row in m]
    last = 1
    pivots = []
    for k in range(SIZE):
        p = g[k][k]
        if p <= 0:
            raise ArithmeticError((h, k, p))
        pivots.append(F(p, scale * last))
        for i in range(k + 1, SIZE):
            for j in range(k + 1, SIZE):
                num = p * g[i][j] - g[i][k] * g[k][j]
                g[i][j], r = divmod(num, last)
                check(r == 0)
        last = p
    return min(pivots)


def main():
    samples = [matrix(i) for i in range(5)]
    weights = [interpolate(i) for i in range(5)]
    print("Interval", LEFT, RIGHT, "margin", PENALTY)
    ran = range(SIZE)
    for h in range(5):
        z = [r[h] for r in weights]
        m = [[dot(z, [a[i][j] for a in samples]) for j in ran] for i in ran]
        x = positive(m, h)
        print("Bernstein", h, "positive pivots", SIZE,
              "minimum times 1000000 rounded down", x * 10**6 // 1)


if __name__ == "__main__":
    main()
