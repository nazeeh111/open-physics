"""Taylor coefficients of the graph score and the field on its boundary."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

from secant import require


def arrays(kernel, field, n):
    B = [row for row in kernel]
    B.append([[t if i * j else 0 for i, t in enumerate(r)] for j, r in enumerate(B[1])])
    # sqrt(1-z^2)
    x = [Q(1), Q(-1, 2)]
    for i in range(2, n // 2 + 1):
        x.append(x[-1] * Q(2 * i - 3, 2 * i))

    def coeff(m, k, i):
        if m % 2 == 0 and m != 12:
            return Q(k == 2 * i + 1)
        return x[k // 2 - i] if not k % 2 and k // 2 >= i else Q(0)

    H = [[[coeff(m, k, i) for i in range(6)] for k in range(n)] for m in range(13)]

    def prod(X, Y):
        cols = list(zip(*Y, strict=True))
        return [
            [
                sum(a * b for a, b in zip(row, col, strict=True) if a and b)
                for col in cols
            ]
            for row in X
        ]

    D = [prod(h, A) for h, A in zip(H, B, strict=True)]
    C = [prod(t, list(zip(*h, strict=True))) for t, h in zip(D, H, strict=True)]
    J = [
        [max(abs(v) for v in z) for z in zip(*r, strict=True)]
        for r in zip(*C, strict=True)
    ]
    return B, H, D, C, J


@lru_cache(None)
def power(k):
    """Index: exponent of a and Fourier frequencies in X and Y, with 2^k suppressed."""
    return [
        (i, u, v, comb(k, i) * comb(i, (u + i) // 2) * comb(k - i, (v + k - i) // 2))
        for i in range(k + 1)
        for u in range(-i, i + 1, 2)
        for v in range(i - k, k - i + 1, 2)
    ]


def grade(d, C, field):
    a = defaultdict(Q)
    if d <= 11:
        for i, k, l, w in power(d):
            a[i, k, l] -= field[d // 2] * w
    for p in range(d):
        j = d - p
        for i, k, l, w in power(j):
            m = abs(3 * k + 5 * l)
            if m >= 12:
                continue
            if m == 1 and i % 2 == 0:
                m = 12
            value = (-1) ** i * Q(w, j) * C[m][p][j - 1]
            if not value:
                continue
            for r, u, v, b in power(p):
                a[i + r, k + u, l + v] += value * b
    # Integrate the angular derivative along radial dilations of the graph
    cost = [Q(0)] * ((d + 1) // 2 + 1)
    for (i, k, l), x in a.items():
        m = abs(3 * k + 5 * l)
        if m == 3 and i % 2:
            cost[(i + 1) // 2] += x
        if m == 5 and i % 2 == 0:
            cost[i // 2] += x
    require(d + 1 < 16, "resonance")
    cost = [q / ((d + 1) * 2**d) for q in cost]
    # Squared L^2 norm estimate after removal of the critical channel.
    terms = defaultdict(list)
    for (i, k, l), x in a.items():
        m = 3 * k + 5 * l
        if abs(m) == 3 and i % 2 or abs(m) == 5 and i % 2 == 0:
            continue
        if x:
            terms[m, i % 2].append((i, k, x))
    z = [defaultdict(Q), defaultdict(Q)]
    for (m, t), grp in terms.items():
        q = z[int(not (abs(m) == 7 and t))]
        for i, k, x in grp:
            for j, l, y in grp:
                q[(i + j) // 2, k - l] += x * y
    norm = [
        [
            sum((x if not l else abs(x)) for (p, l), x in q.items() if p == j)
            * Q(2, 4**d)
            for j in range(d + 1)
        ]
        for q in z
    ]
    return cost, norm
