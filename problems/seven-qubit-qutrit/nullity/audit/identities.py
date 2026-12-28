"""Formal contraction tests. No numerical state and no solution of the code equations."""

from itertools import product
from collections import Counter

Q = range(4)
P = range(16)
pairs = list(product(Q, repeat=2))
counts = Counter()


def sign(a, b):
    return (-1) ** ((a & b).bit_count())


# A tuple denotes the monomial
#   L[i,j] conj(L'[p,q]) conj(eta[r]) eta[s].
# Take its real part. Even before doing so the following coefficient
# checks hold. L and L' need not come from the same two columns.
def expanded(terms):
    A = Counter()
    for u, v, w, x, c in terms:
        for d in Q:
            A[u ^ d, v ^ d, w ^ d, x ^ d, u ^ v ^ d, w ^ x ^ d] += c
    return A


def expect(tag, terms, raw):
    B = Counter()
    for i, j, p, q, r, s, c in raw:
        B[i, j, p, q, r, s] += c
    if expanded(terms) != B:
        raise ValueError((tag, "monomial coefficients differ"))
    counts[tag] += 1


def trace_mean(k, l):
    """Tr(M_(k+l) H(E_k)) times the raw mean r_l."""
    m = k ^ l
    for i, j, r in product(Q, repeat=3):
        yield (
            i,
            j,
            i ^ (m & 3),
            j ^ (k & 3),
            r ^ (l & 3),
            r,
            sign(m >> 2, i) * sign(k >> 2, j) * sign(l >> 2, r),
        )


def run():
    counts.clear()
    for k in P:
        x, z = k & 3, k >> 2
        for v, d in pairs:
            expect(
                "shifted contraction",
                ((u, v, u ^ d, v ^ x, sign(z, u)) for u in Q),
                (
                    (i, j, i ^ d, j ^ x, i ^ v, i ^ v ^ d ^ x, sign(z, i ^ v) * sign(z, j))
                    for i, j in pairs
                ),
            )
        expect(
            "same fibre left",
            ((i, j, i ^ x, j ^ x, sign(z, i ^ j)) for i, j in pairs),
            trace_mean(k, 0),
        )
        expect(
            "same fibre right",
            ((i, j, i ^ x, j, sign(z, j ^ x)) for i, j in pairs),
            trace_mean(0, k),
        )
        expect(
            "squared mean",
            ((i, j, i, j ^ x, sign(z, i)) for i, j in pairs),
            (
                (i, j, i, j ^ x, r, r ^ x, sign(z, j) * sign(z, r))
                for i, j, r in product(Q, repeat=3)
            ),
        )
        for l in P:
            t, w = l & 3, l >> 2
            m = k ^ l
            expect(
                "product",
                (
                    (i, j, i ^ x ^ t, j ^ x, sign(z, j) * sign(m >> 2, i) * sign(w, i ^ j ^ t))
                    for i, j in pairs
                ),
                trace_mean(k, l),
            )
        for i, j, r in product(Q, repeat=3):
            b = i ^ j ^ r ^ x
            expect(
                "known zero",
                ((i ^ w, j ^ w, r ^ w, b ^ w, sign(z, w ^ i ^ j)) for w in Q),
                ((i ^ d, j ^ d, r ^ d, b ^ d, h, h ^ x, sign(z, d) * sign(z, h)) for d, h in pairs),
            )
        expect(
            "quadratic form",
            ((i, x, j, x, sign(z, i ^ j)) for i, j in pairs),
            ((i, c, j, c, i ^ x, j ^ x, sign(z, i ^ j)) for i, j, c in product(Q, repeat=3)),
        )
        expect(
            "nonzero expectation",
            ((i, i ^ j ^ x, j, i ^ j ^ x, sign(z, i ^ j)) for i, j in pairs),
            ((i, c, j, c, j ^ x, i ^ x, sign(z, i ^ j)) for i, j, c in product(Q, repeat=3)),
        )
    expect("trace", ((i, j, i, j, 1) for i, j in pairs), trace_mean(0, 0))
    return dict(counts)


if __name__ == "__main__":
    print(run())
