#!/usr/bin/env python3
"""Independent exact computation of Goel's fixed three-use witness."""

from fractions import Fraction as F


U = [0, 52, 52, 0, 52, 0, 0, 5]
V = [-5, 0, 0, 72, 0, 72, 72, 0]
D = range(8)


def output(t, v):
    """Apply depolarization on each bit to the real outer product v U^T."""
    x = [[F(v[i] * U[j]) for j in D] for i in D]
    a, b = (1 + t) / 2, (1 - t) / 2
    for bit in (1, 2, 4):
        x = [[t * x[i][j] if (i ^ j) & bit else
              a * x[i][j] + b * x[i ^ bit][j ^ bit] for j in D] for i in D]
    return x


def solve(rows):
    """Gaussian elimination with exact pivots."""
    for i, row in enumerate(rows):
        pivot = row[i]
        if not pivot:
            raise ArithmeticError("singular leading minor")
        row[i:] = [x / pivot for x in row[i:]]
        for j, other in enumerate(rows):
            if i != j and other[i]:
                other[i:] = [a - other[i] * b for a, b in zip(other[i:], row[i:])]
    return [row[-1] for row in rows]


def ratio(q):
    """Solve B X + X B = C and check the full residual."""
    t = 1 - 4 * q / 3
    b, c = output(t, U), output(t, V)
    pairs = [(i, j) for i in D for j in D]
    rows = [[(b[i][k] if j == l else 0) + (b[l][j] if i == k else 0)
             for k, l in pairs] + [c[i][j]] for i, j in pairs]
    flat = solve(rows)
    x = [flat[i:i + 8] for i in range(0, 64, 8)]
    for i, j in pairs:
        if sum(b[i][k] * x[k][j] + x[i][k] * b[k][j] for k in D) != c[i][j]:
            raise ArithmeticError("nonzero Sylvester residual")
    return sum(x[i][j] * c[i][j] for i, j in pairs) / sum(a * a for a in V)


def main():
    if sum(a * b for a, b in zip(U, V)) != 0 or any(
        sum(a * a for a in w) != n for w, n in ((U, 8137), (V, 15577))
    ):
        raise ArithmeticError("incorrect input vectors")
    q0 = F(11069611, 50000000)
    for q in (q0, q0 + F(1, 10**8), F(4873, 20000)):
        gap = ratio(q) - F(1, 2)
        if q == q0:
            if not 2576179 < 10**15 * gap < 2576180:
                raise ArithmeticError("published interval missed")
        elif gap >= 0:
            raise ArithmeticError("unexpected strict witness at comparison point")
        print(f"q={q}  R-1/2={gap}")


if __name__ == "__main__":
    main()
