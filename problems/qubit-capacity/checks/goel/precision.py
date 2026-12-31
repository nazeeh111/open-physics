#!/usr/bin/env python3
"""Regenerate one exact three-use witness and check it by all 64 Paulis."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import permutations

D = Decimal
BITS = (1, 2, 4)
I = range(8)
TARGET = Fraction(2213922215771245806174131558017190574851975711386938620173, 10**58)


def move(i, permutation):
    return sum(dst for src, dst in zip(BITS, permutation) if i & src)


def orbit(i, j):
    return tuple(sorted({(move(i, p), move(j, p)) for p in permutations(BITS)}))


# A permutation-invariant matrix from odd to even parity, or vice versa.
ORBITS = sorted({orbit(i, j) for i in I for j in I if (i ^ j).bit_count() % 2})


def outer(v, u):
    return [[x * y for y in u] for x in v]


def depolarize(x, q):
    t = 1 - 4 * q / 3
    p, r = (1 + t) / 2, (1 - t) / 2
    for h in BITS:
        x = [[t * x[i][j] if (i ^ j) & h else p * x[i][j] + r * x[i ^ h][j ^ h]
              for j in I] for i in I]
    return x


def candidate(z, q):
    """Solve two Sylvester equations on ten orbits with decimal arithmetic."""
    u = [z if i == 7 else D(int(i.bit_count() == 1)) for i in I]
    vs = [[D(int(i.bit_count() == n)) for i in I] for n in (0, 2)]
    b = depolarize(outer(u, u), q)
    cs = [depolarize(outer(v, u), q) for v in vs]
    rows = []
    for tile in ORBITS:
        i, j = tile[0]
        row = [sum((b[i][k] if m == j else D(0)) + (b[m][j] if k == i else D(0))
                   for k, m in part) for part in ORBITS]
        rows.append(row + [c[i][j] for c in cs])

    for i, row in enumerate(rows):
        pivot = row[i]
        row[i:] = [a / pivot for a in row[i:]]
        for j, other in enumerate(rows):
            if j != i and other[i]:
                other[i:] = [a - other[i] * b for a, b in zip(other[i:], row[i:])]

    def inner(i, j):
        return sum(sum(cs[i][s][t] for s, t in tile) * row[-2 + j]
                   for row, tile in zip(rows, ORBITS))

    # Optimize the excess over (x² + 3)/2 at v = x e_000 + e_011 + e_101 + e_110.
    x = inner(0, 1) / (D("0.5") - inner(0, 0))
    excess = inner(1, 1) + x * inner(0, 1) - D("1.5")
    w = [[D(0)] * 8 for _ in I]
    for row, tile in zip(rows, ORBITS):
        for i, j in tile:
            w[i][j] = x * row[-2] + row[-1]
    return excess, u, w


def search():
    """A numerical search chooses the integers. Only the integer check is a proof."""
    with localcontext() as ctx:
        ctx.prec = 140
        z, q = D("0.0963963"), D("0.22139222157712458")
        for k in range(7):
            h = D(10) ** (-18 - 4 * k)
            a, b, c, d = (candidate(s, t)[0] for s, t in
                          ((z - h, q), (z, q), (z + h, q), (z, q + h)))
            z -= h * (c - a) / (2 * (a - 2 * b + c))
            q -= h * b / (d - b)
        _, u, w = candidate(z, D(TARGET.numerator) / D(TARGET.denominator))
        scale = 10**31
        return [round(i * scale) for i in u], [[round(i * scale) for i in row] for row in w]


def paulis(x, q):
    """Apply (3b)^3 D_(a/b)^⊗3 to x using phase and flip masks, including Y."""
    a, b = q.numerator, q.denominator
    y = [[0] * 8 for _ in I]
    for f in I:
        for g in I:
            k = (f | g).bit_count()
            probability = a**k * (3 * (b - a))**(3 - k)
            for i in I:
                for j in I:
                    sign = -1 if ((i ^ j) & g).bit_count() % 2 else 1
                    y[i][j] += sign * probability * x[i ^ f][j ^ f]
    return y


def dot(x, y):
    return sum(i * j for i, j in zip(x, y))


def quadratic(u, w, q):
    """Exact scaled deficit for Z = w^T. A positive result violates the bound."""
    wt = list(zip(*w))
    h = [[dot(w[i], w[j]) + dot(wt[i], wt[j]) for j in I] for i in I]
    v = [dot(row, u) for row in paulis(w, q)]
    second = [dot(row, u) for row in paulis(h, q)]
    return 2 * dot(v, v) - (3 * q.denominator)**3 * dot(u, second)


def main():
    u, w = search()
    print("u =", u)
    print("W =")
    for row in w:
        print(" ", row)
    for q, want_positive in ((TARGET, True), (TARGET + Fraction(1, 10**60), False),
                             (Fraction(4873, 20000), False)):
        gap = quadratic(u, w, q)
        if (gap > 0 if want_positive else gap < 0) is False:
            raise ArithmeticError(f"unexpected sign at {q}")
        print(f"q = {q}\nscaled deficit = {gap}")


if __name__ == "__main__":
    main()
