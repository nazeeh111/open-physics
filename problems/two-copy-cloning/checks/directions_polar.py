#!/usr/bin/env python3
"""Second evaluation of the printed forms by complete polarization at all six nodes.

Read the decoded data from directions_cross.py.
Decompose each positive Gram into rational weighted rank-one columns.
Evaluate the unscaled quadratic directly, multiplying by t at the end.
"""

from hashlib import sha256
from itertools import product
from pathlib import Path

import directions_cross as rec

R = range(4)


def split(D):
    # Subtract the last nonzero column's outer product at each step.
    a = D
    for k in range(len(D) - 1, -1, -1):
        assert a[k][k] > 0
        weight, column = 1 / a[k][k], a[k]
        yield weight, column
        a = [
            [val - weight * x * y for val, x in zip(row, column)]
            for row, y in zip(a, column)
        ]
    assert all(not any(row) for row in a)


def lists(i, D, t):
    for nu in R:
        for w, column in split(D[int(i >= 2), min(2, nu)]):
            v, m, s, n, r = column[:5]
            e = -1 if i % 2 else 1
            if i < 2 and nu == 3:
                e *= -1
            ell = [0] * 4
            ell[i] = column[5]
            if i <= 1:
                ell[2:] = [v, v]
            else:
                ell[5 - i] = column[6]
            M = [[0] * 4, [0] * 4]
            for sign in [1, -1]:
                p = (m + sign * e * r) / 2
                q = t * v / 2 - p
                u = (e * n + sign * s) / 2
                M.append([p, p, q + u, q - u])
            yield nu, w / (1 + (nu >= 2)), ell, M


def direct(x, j, D):
    t = (38 + x) / 100
    alpha, lam = 1 / t, (2 - t - t * t) / (4 * t)
    F = [D[0, 0][0][r] + D[0, 1][0][r] for r in R]
    r0 = D[0, 2][0][4]
    H00 = F[0] + D[0, 2][0][0]
    entries = [list(lists(i, D, t)) for i in R]
    C = [
        [
            sum(w * M[k][a] * M[k][b] for _, w, _, M in entries[0] for k in (2, 3))
            for a in R
        ]
        for b in R
    ]
    # Pre-sum the rank-one scalar contributions, keeping labels and shifts.
    mix = {}
    for i, k, l, nu in product(R, (2, 3), R, R):
        terms = [(w, ell[l], M[k]) for n, w, ell, M in entries[i] if n == nu]
        mix[i, k, l, nu] = (
            sum(w * y * y for w, y, _ in terms),
            [sum(w * y * row[r] for w, y, row in terms) for r in R],
        )

    def Lterm(shift, z):
        if not any(z):
            return 0
        a, b, c, d = z[0] + z[1], z[0] - z[1], z[2] + z[3], z[2] - z[3]
        L = (
            j[1] * (a - c) ** 2
            + (t - 1 - 2 * t * F[1]) * a * a
            + 2 * t * (1 - t * F[0] + F[1]) * c * c
            + j[2] * d * d
        ) / 2
        if shift >= 2:
            return L
        K = (
            j[4] * (a - c) ** 2
            + (4 - t * j[3] - 4 * t * r0) * a * a
            + j[3] * b * b
            + (4 * lam + 4 * t * r0) * a * c
            + j[5] * d * d
        ) / 2
        mean = (
            alpha * sum(u * u for u in z)
            - lam * sum(z) ** 2 / 4
            - sum(z[i] * C[i][k] * z[k] for i, k in product(R, R))
        )
        return 2 * mean - L + (-1) ** shift * K

    def value(h, s, support):
        # Fill actual scalar records. No coefficient symmetrization.
        records = [[[0] * 4 for _ in R] for _ in range(5)]
        for idx, k, l in support:
            records[idx][k][l] = 1
            records[idx][l][k] = s
        Z = records[4]
        A = sum(records[i][i][h] for i in R)
        B = sum(row[h] for row in Z)
        total = -lam * A * (A + 2 * B)
        total += sum(Lterm(h ^ l, z) for l, z in enumerate(zip(*Z)))
        for i, k, l in product(R, repeat=3):
            a = records[i][k][l]
            if not a:
                continue
            total += alpha * a * a - 4 * a * Z[k][l]
            for p in range(i + 1, 4):
                beta = j[7]
                if (i, p) == (0, 1):
                    beta = j[6] if k == 0 else alpha - H00
                elif (i, p) == (2, 3):
                    beta = j[8] if k == 2 else j[9]
                total += 2 * beta * a * records[p][k ^ i ^ p][l]
            if k >= 2:
                for nu in R:
                    left, right = mix[i, k, l, nu]
                    total -= left * a * a
                    total += (
                        4 * a * sum(right[r] * Z[r][l ^ nu] for r in R if Z[r][l ^ nu])
                    )
        return t * total

    return value


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    print("Polarization SHA256", sha256(Path(__file__).read_bytes()).hexdigest())
    print("Reconstruction SHA256", sha256(Path(rec.__file__).read_bytes()).hexdigest())
    j, D, H = rec.decode(rec.frac_inputs(rec.PAPER))
    cov, C = rec.moments(D, H)
    tables = rec.shifted_tables(j, D, C)
    cases = {(h, s): rec.form(h, s, j, H, cov, tables) for h, s in product(R, (1, -1))}
    total = 0
    for x in rec.NODES:
        value = direct(
            x, [None] + [q(x) for q in j[1:]], {k: rec.at(g, x) for k, g in D.items()}
        )
        count = 0
        for (h, s), (labels, V) in cases.items():
            exact = rec.at(V, x)
            diagonal = [value(h, s, [label]) for label in labels]
            for i, left in enumerate(labels):
                assert diagonal[i] == exact[i][i]
                count += 1
                for k, right in enumerate(labels[:i]):
                    off = value(h, s, [left, right]) - diagonal[i] - diagonal[k]
                    assert off == 2 * exact[i][k], (
                        x,
                        h,
                        s,
                        left,
                        right,
                        off,
                        exact[i][k],
                    )
                    count += 1
        print("x =", x, "all eight forms match on", count, "upper triangle entries")
        total += count
    print("PASS.", total, "entries recovered by scalar evaluations.")


if __name__ == "__main__":
    main()
