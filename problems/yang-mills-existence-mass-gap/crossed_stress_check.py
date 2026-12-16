#!/usr/bin/env python3
"""Exact finite checks for crossed-stress.tex.

Python 3.10+, standard library only. These rational identities do not
verify the infinite-volume limits, the Ward hypotheses or a mass gap.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial

A = range(4)
I = range(3)
PAIRS = tuple(combinations_with_replacement(A, 2))


def delta(i, j):
    return int(i == j)


def dot(x, y):
    return sum(u * v for u, v in zip(x, y))


def check_boost():
    """Boost all spatial rest indices and explicitly remove the trace."""
    count = 0
    for u, m in product(product((-2, -1, 1, 2), repeat=3),
                        (Q(2, 3), Q(7, 4), Q(5))):
        v = [Q(i, 5) for i in u]
        r = dot(v, v)
        E = m * (1 + r) / (1 - r)
        p = [2 * m * vi / (1 - r) for vi in v]
        assert E * E - dot(p, p) == m * m
        boost = [[x / m for x in p]]
        boost.extend([[delta(i, j) + p[i] * p[j] / (m * (m + E))
                       for j in I] for i in I])
        # The rest-space test for stress entry (a,b) is a symmetric matrix.
        def test(a, b):
            return tuple(tuple((boost[a][i] * boost[b][j]
                                + boost[a][j] * boost[b][i]) / 2
                               for j in I) for i in I)

        for X, Y, answer in (
            (test(0, 1), test(2, 3), E * p[0] * p[1] * p[2]),
            (test(0, 0), test(0, 0), dot(p, p) ** 2)
        ):
            tx = sum(X[i][i] for i in I)
            ty = sum(Y[i][i] for i in I)
            scalar = tx * ty / 3
            shear = sum(dot(x, y) for x, y in zip(X, Y)) - scalar
            assert 3 * m ** 4 * scalar == answer
            assert 3 * m ** 4 * shear == 2 * answer
            count += 1
    return count


def check_single():
    """All invisible polynomial modes, positivity and the signed stencil."""
    count = 0
    for e, u0, h in product(range(1, 23), range(1, 20),
                             (Q(1, 15), Q(4, 13), Q(7, 5))):
        A0, A1, A2, A3 = [(u0 + k * h) ** 2 for k in range(4)]
        assert A0 - 3 * A1 + 3 * A2 == A3
        mixed = 0
        for k in product((0, 1), repeat=3):
            u = u0 + h * dot(k, (1, 2, 4))
            s = e - u
            corr = -e**2 * s + 2 * e * s**2
            mixed += (-1) ** sum(k) * corr
            new = u**2 * max(s, 0) + corr
            assert new >= 0
            if s >= 0:
                assert new == s**3
        assert mixed == 0
        count += 1
    # Coefficients in K after applying all three derivatives. The three
    # binary slots choose differentiation of the bump or of the primitive.
    coeff = [0] * 4
    for k in product((0, 1), repeat=3):
        i = sum(k)
        j = 3 - i
        if j <= 2:
            coeff[i] += (-1) ** i * (-1) ** j * 2 // factorial(2 - j)
    assert coeff == [0, -6, -6, -1]
    return count


@lru_cache(None)
def derivative(x, ids):
    """Exact value of partial(ids) of 1/|x|^2 by a polynomial recurrence."""
    r2 = dot(x, x)
    if not ids:
        return Q(1, r2)
    # Differentiate (|x|^2) G(x) = 1. Each index is distinguished.
    answer = 0
    for i, a in enumerate(ids):
        rest = ids[:i] + ids[i+1:]
        answer -= 2 * x[a] * derivative(x, rest)
        for j, b in enumerate(ids):
            if i < j and a == b:
                answer -= 2 * derivative(x, ids[:i] + ids[i+1:j] + ids[j+1:])
    return answer / r2


def scalar(a, b):
    # Improved scalar tensor, with Laplacian and equation-of-motion
    # factors retained. A tuple of indices represents a derivative jet.
    out = [(Q(2, 3), (a,), (b,)), (-Q(1, 3), (), (a, b))]
    if a == b:
        for j in A:
            out.extend([(-Q(1, 6), (j,), (j,)), (Q(1, 3), (), (j, j))])
    return out


def maxwell(a, b):
    out = [(Q(1), (a, j), (b, j)) for j in A]
    if a == b:
        out.extend([(-Q(1, 2), (i, j), (i, j))
                    for i in A for j in A if i < j])
    return out


def wick(coeff1, coeff2, cov):
    return sum(u * v * (cov(i, k) * cov(j, l) + cov(i, l) * cov(j, k))
               for u, i, j in coeff1 for v, k, l in coeff2)


def check_free():
    """Full four-index identity, via independent Wick contractions."""
    count = 0
    for x in ((1, 0, 0, 0), (3, 1, -1, 1), (1, 2, 3, 4)):
        @lru_cache(None)
        def jet(i, j):
            return (-1)**len(j) * derivative(x, tuple(sorted(i + j)))

        @lru_cache(None)
        def curl(i, j):
            a, b = i
            c, d = j
            return (delta(b, d) * jet((a,), (c,))
                    - delta(a, d) * jet((b,), (c,))
                    - delta(b, c) * jet((a,), (d,))
                    + delta(a, c) * jet((b,), (d,)))

        for ab, cd in product(PAIRS, repeat=2):
            sf = wick(scalar(*ab), scalar(*cd), jet)
            mf = wick(maxwell(*ab), maxwell(*cd), curl)
            assert 12 * sf == mf, (x, ab, cd, sf, mf)
            if x == (1, 0, 0, 0) and ab == cd == (1, 2):
                # Jets use 1/|x|^2 rather than 1/(4 pi^2 |x|^2).
                assert sf / 16 == Q(1, 6)
                assert mf / 16 == 2
            count += 1
    return count


def check_constants():
    # Integrals in units omitting pi powers, using Gamma(n+1)=n!.
    general = Q(2 * 4**4 * factorial(3), 16)
    double = Q(factorial(3) * factorial(2)**2, factorial(5))
    assert general == 192 and double == Q(1, 5)
    for g in range(2, 250):
        assert 9 * Q(g, 144) * general / 4 == 3 * g
        assert 6 * Q(5 * g, 2) * double == 3 * g
        assert Q(g, 240) * 3 * Q(2, 3) == Q(g, 120)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are active.")
    print("rest polarization identities:", check_boost())
    print("polynomial stencils:", check_single())
    print("full Wick tensor comparisons:", check_free())
    check_constants()
    print("heat and spectral constants: OK")

