"""Rebuild the four states and two measurement tables from rational matrices.

The spectra, partial traces, positivity bound and table checks are exact.
The decimal values are an independent numerical comparison for the gaps.
"""

if not __debug__:
    raise RuntimeError("Do not disable assertions for this check.")
from decimal import Decimal as D
from decimal import getcontext
from fractions import Fraction as F
from itertools import product

getcontext().prec = 82


def dec(x):
    return D(x.numerator) / D(x.denominator)


def mm(A, B):
    return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def I(n):
    return [[F(r == c) for c in range(n)] for r in range(n)]


def sumM(*mats):
    return [[sum(c) for c in zip(*rs)] for rs in zip(*mats)]


def scale(A, x):
    return [[v * x for v in r] for r in A]


def kron(A, B):
    return [[a * b for a in r for b in s] for r in A for s in B]


def char(A):
    n = len(A)
    coeff = [F(1)]
    V = I(n)
    # Faddeev-LeVerrier
    for j in range(1, n + 1):
        V = mm(A, V)
        coeff.append(-tr(V) / j)
        V = sumM(V, scale(I(n), coeff[-1]))
    assert all(z == 0 for r in V for z in r)
    return coeff


def pmul(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def entropy(p):
    assert all(x >= 0 for x in p)
    return -sum(x * x.ln() for x in p if x) / D(2).ln()


def table(A, B, rho):
    p = [[tr(mm(kron(a, b), rho)) for b in B] for a in A]
    assert min(x for r in p for x in r) > 0
    row = [sum(r) for r in p]
    col = [sum(r) for r in zip(*p)]
    means = [(p[0][j] - p[1][j]) / col[j] for j in range(3)]
    mi = (
        sum(
            dec(x) * dec(x / (row[i] * col[j])).ln()
            for i, r in enumerate(p)
            for j, x in enumerate(r)
        )
        / D(2).ln()
    )
    return row, col, means, mi


X = [[0, 1], [1, 0]]
Z = [[1, 0], [0, -1]]
PX = [scale(sumM(I(2), scale(X, d)), F(1, 2)) for d in (1, -1)]
PZ = [scale(sumM(I(2), scale(Z, d)), F(1, 2)) for d in (1, -1)]
R = [[[F(i == j == a) for i in range(3)] for j in range(3)] for a in range(3)]
# For a real symmetric density only Re Q contributes. The real parts of the Fourier projectors are rational.
Q = [
    [[F(1, 3) if i == j or a == 0 else -F(1, 6) for i in range(3)] for j in range(3)]
    for a in range(3)
]
Pi = [[F(1), 0, 0], [0, F(1, 2), F(1, 2)], [0, F(1, 2), F(1, 2)]]
U = sumM(R[0], scale(Pi, F(-1, 2)))
V = sumM(Q[0], scale(Pi, F(-1, 2)))
delta = F(1, 12)
reported = iter([4896434756, 11255448396, 5519625960, 12194390413])
for m, s in product([F(593933, 1450000), F(9, 20)], [F(0), F(1, 10)]):
    t = (1 - s) / 2
    alpha = scale(sumM(I(2), scale(X, m), scale(Z, m)), F(1, 2))
    tau = sumM(scale(Pi, t - s), scale(I(3), s))
    rho = sumM(
        kron(alpha, tau),
        scale(kron(X, sumM(U, scale(V, -F(1, 3)))), delta),
        scale(kron(Z, sumM(V, scale(U, -F(1, 3)))), delta),
    )
    assert tr(rho) == 1
    assert alpha == [
        [sum(rho[i * 3 + k][j * 3 + k] for k in range(3)) for j in range(2)]
        for i in range(2)
    ]
    assert tau == [
        [sum(rho[i + k * 3][j + k * 3] for k in range(2)) for j in range(3)]
        for i in range(3)
    ]
    a2 = 4 * delta**2 / 54
    b2 = m**2 * t**2 / 2 + 16 * delta**2 / 27
    p = [1, -t, t**2 / 4 - a2 - b2]
    plane = pmul(p, p)
    plane[-1] -= 4 * a2 * b2
    ch = pmul(plane, [1, -s, s * s * (1 - 2 * m * m) / 4])
    assert char(rho) == ch
    # certify smallest plane root exceeds .045 with rational bounds only
    u = t / 2 - F(45, 1000)
    assert u > 0 and u * u - a2 - b2 > 0 and (u * u - a2 - b2) ** 2 > 4 * a2 * b2
    assert 1 > 2 * m * m
    tau0, cp, means, i1 = table(PX, R, rho)
    tau1, cq, means1, i2 = table(PZ, Q, rho)
    assert tau0 == tau1 == [(1 + m) / 2, (1 - m) / 2]
    assert cp == cq == [t, (1 - t) / 2, (1 - t) / 2]
    assert (
        means
        == means1
        == [m + 10 * delta / (9 * t)] + [m - 10 * delta / (9 * (1 - t))] * 2
    )
    ea = [(D(1) + i * D(2).sqrt() * dec(m)) / 2 for i in (-1, 1)]
    planeexpr = [
        dec(t) / 2 + i * dec(a2).sqrt() + j * dec(b2).sqrt()
        for i, j in product([-1, 1], repeat=2)
    ]
    ev = planeexpr + [dec(s) * x for x in ea]
    J = entropy(ea) + entropy([dec(t), dec(t), dec(s)]) - entropy(ev)
    gap = J - i1 - i2
    assert int(gap * D(10) ** 12) == next(reported)
    print(
        m,
        s,
        sum(x > 0 for x in ev),
        *(format(x, ".19f") for x in (min(planeexpr), i1 + i2, J, gap)),
        int(gap * D(10) ** 12),
    )
