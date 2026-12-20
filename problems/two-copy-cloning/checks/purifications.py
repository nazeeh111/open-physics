#!/usr/bin/env python3
"""Six inner products with a separate purification allowed on one edge.

A, P, Q and B are accepted columns for 00, 01, 10 and 11. The numbers
are column quotients. The second quotient uses R in place of P in just
the B,P term, and is not the score of a strategy.
"""

from fractions import Fraction as F
from itertools import product


def score():
    k, a = F(5, 13), F(20, 21)
    c, s = F(144, 145), F(17, 145)
    assert c * c + s * s == 1
    G = range(2)

    def d(i):
        return i, i, i

    def h(i):
        return 1 - i, i, 1 - i

    def extra(i):
        return i, 1 - i, 1 - i

    # Index the two referee bits first, then Alice's and Bob's three bits.
    A, B, P, Q, R = {}, {}, {}, {}, {}
    for i, j in product(G, G):
        for r in G:
            u = i, r, r
            v = r, j, r
            A[i, j, (i, j, r), d(r)] = a / 2
            B[i, j, d(r), (i, j, r)] = a / 2
            Q[i, j, v, u] = F(1, 2)
            for C in P, R:
                C[i, j, u, v] = (c if i == r else F(1)) / 2
                if i == r:
                    C[i, j, h(1 - i), v] = -s / 2
        Q[i, j, extra(j), h(i)] = k / 2
        P[i, j, h(i), extra(j)] = k * c / 2
        P[i, j, d(1 - i), extra(j)] = k * s / 2
        for z, r in enumerate((F(3, 5), F(4, 5))):
            R[i, j, h(i), (z, j, 1 - z)] = k * c * r / 2
            R[i, j, d(1 - i), (z, j, 1 - z)] = k * s * r / 2

    def dot(U, V):
        return sum((x * V.get(t, 0) for t, x in U.items()), F())

    # Trace out Bob. Entries are indexed by the other two systems.
    def gram(U):
        values = {}
        for x, cx in U.items():
            for y, cy in U.items():
                if x[-1] != y[-1]:
                    continue
                idx = (x[:3], y[:3])
                values[idx] = values.get(idx, F()) + cx * cy
        return {z: v for z, v in values.items() if v}

    assert gram(P) == gram(R)
    norm = sum(dot(U, U) for U in [A, B, P, Q])
    assert norm == 4 * a * a + 2 * (2 + k * k)
    terms = [dot(A, B), dot(A, P), dot(A, Q), dot(B, P), dot(B, Q), dot(P, Q)]
    assert terms == [a * a / 2, a * (1 + c) / 2, a, a * c, a, (c + k * (1 + c)) / 2], (
        terms
    )
    assert dot(B, R) == a * c + 7 * a * k * s / 10
    same = (norm + 2 * sum(terms)) / (4 * norm)
    relaxed = same + (dot(B, R) - dot(B, P)) / (2 * norm)
    assert same == F(196574291, 342528280)
    assert relaxed == F(197224031, 342528280) > F(5757, 10000)
    return same, relaxed


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for label, x in zip(("Shared column", "One replacement"), score(), strict=True):
        print(label, x, float(x))
