"""Check the Pauli lift using real matrices E=(I,X,iY,Z) and rational amplitude ratios.

Test every ordered pair of basis observables. All input tensors use real
matrices, absorbing the phase of the second Pauli into its Kraus label.
For the attaining state we use the ratios z xi_j/xi_i, so its square roots
do not enter the calculation. No floating point or external packages.
"""

from fractions import Fraction as F
from itertools import product


def add(*ms):
    return [[sum(c) for c in zip(*rs)] for rs in zip(*ms)]


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def tra(a):
    return [list(row) for row in zip(*a)]


def scal(x, a):
    return [[x * c for c in r] for r in a]


def diag(a):
    return [[v * int(i == j) for j in range(len(a))] for i, v in enumerate(a)]


def ant(a, b):
    return add(mul(a, b), mul(b, a))


def tensor(a, b):
    return [[v * w for v in r for w in s] for r in a for s in b]


def inv(a):
    n = len(a)
    x = [r + s for r, s in zip(a, diag([F(1)] * n))]
    for i in range(n):
        x[i] = [z / x[i][i] for z in x[i]]
        for j in range(n):
            if i != j:
                x[j] = [v - x[j][i] * w for v, w in zip(x[j], x[i])]
    return [r[n:] for r in x]


def col(a):
    return [[x] for x in a]


def vec(a):
    return tra(a)[0]


E = [diag([1, 1]), [[0, 1], [1, 0]], [[0, 1], [-1, 0]], diag([1, -1])]


def check(a, b, c, d):
    assert a > b + c + d and b >= c >= d >= 0 and c > 0
    amp = [a, b, c, d]
    t = sum(x * x for x in amp)
    p = [F(x * x, t) for x in amp]
    A, B, C, D = p
    H = 2 * sum(x * x for x in p) - 1
    S = 4 * (A * B * C + A * B * D + A * C * D + B * C * D)
    tau = F(4 * a * b * c * d, t * t)
    W = S * H + 2 * tau**2
    T = H + 2 * S
    theta = tau * T / W
    h = (S * H + S * S + tau**2) / W
    r = S * (H * H - 4 * tau * tau) / (S * H + S * S + tau**2)
    ad = F(a * a - (b + c + d) ** 2, t)
    assert 0 < r < ad < 1 and (d == 0 or theta > 0)
    # The same odds formula must reduce to the depolarizing formula.
    if b == c == d:
        v = A - B
        assert r == 6 * v * v / (2 + v) - 1

    x = [1] + [2 * (A + u) - 1 for u in p[1:]]
    K = [0] + [h / z for z in x[1:]]

    # The Pauli multiplication table has two links per traceless label.
    def link(i, m):
        return F(2 * amp[m] * amp[m ^ i], t)

    def coeff(i, m):
        return (
            link(i, m)
            + theta * link(i, next(k for k in range(4) if k not in (m, m ^ i)))
        ) / x[i]

    w = [[F(amp[m ^ i]) * coeff(i, m) for i in (1, 2, 3)] for m in range(4)]
    gram = add(scal(F(1, t), mul(tra(w), w)), scal(r, mul(col(K[1:]), [K[1:]])))
    # Project the scalar observable on the three traceless columns.
    q = mul(inv(gram), col(x[1:]))
    delta = 1 - mul([x[1:]], q)[0][0]
    assert delta >= 0
    beta = delta / (r + delta)
    K[0] = beta + (1 - beta) * mul([K[1:]], q)[0][0]
    w0 = vec(add(scal(beta, col(amp)), scal(1 - beta, mul(w, q))))
    U = [diag([v / b if b else F(0) for v, b in zip(w0, amp)])]
    for i in range(1, 4):
        U.append(
            [
                [
                    coeff(i, m) * F(tr(mul(mul(E[m], E[i]), tra(E[n]))), 2)
                    if amp[m] * amp[n]
                    else F(0)
                    for n in range(4)
                ]
                for m in range(4)
            ]
        )

    def N(z):
        return add(*(scal(v, mul(mul(tra(y), z), y)) for y, v in zip(E, p)))

    def M(z):
        return [
            [F(amp[m] * amp[n], t) * tr(mul(mul(E[m], z), tra(E[n]))) for n in range(4)]
            for m in range(4)
        ]

    def Ms(z):
        return add(
            *(
                scal(F(amp[m] * amp[n], t) * z[m][n], mul(tra(E[m]), E[n]))
                for m, n in product(range(4), repeat=2)
            )
        )

    for i in range(4):
        assert N(E[i]) == add(Ms(U[i]), scal(r * K[i], E[i])), i
        for j in range(4):
            z = mul(tra(E[i]), E[j])
            assert N(z) == add(
                Ms(mul(tra(U[i]), U[j])),
                scal(r * K[i] * K[j], z),
                scal(beta * r * int(i == 0 == j), E[0]),
            ), (i, j)
    # Wrong ordering reverses the sign in a non-commuting product.
    assert N(mul(tra(E[1]), E[2])) != add(
        Ms(mul(U[2], tra(U[1]))), scal(r * K[1] * K[2], mul(tra(E[1]), E[2]))
    )

    def alpha(i):
        l = A + p[i]
        R = (1 - l) * link(i, 0) ** 2 - l * link(i, 3) ** 2
        mu = T * R / W / x[i]
        assert mu > 0 and mu == 1 + 2 * x[i] * (h - 1) / (x[i] - x[3] * x[3 - i])
        return (1 - mu) / (1 + mu)

    assert 0 <= alpha(1) * alpha(2) < 1
    P = [tensor(e, e) for e in E]
    for i in (1, 2):
        j = 3 - i
        y = alpha(i) * x[j] / x[i]
        assert ant(P[3], P[j]) == scal(2, P[i])
        for channel, lift in ((N, E), (M, U)):
            Z = [tensor(v, e) for v, e in zip(lift, E)]
            Y = [tensor(channel(e), e) for e in E]
            assert scal(2 * (K[i] + y * K[j]), Y[i]) == add(
                ant(Y[0], Z[i]), scal(y, ant(Y[3], Z[j]))
            ), (i, channel.__name__)
    return r


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    ps = [
        (a, b, c, d)
        for a in range(3, 13)
        for b in range(1, a)
        for c in range(1, b + 1)
        for d in range(c + 1)
        if b + c + d < a
    ] + [
        (101, 10, 9, 1),
        (100, 12, 3, 1),
        (100, 4, 3, 0),
        (20, 5, 4, 1),
        (900, 898, 1, 0),
        (900, 897, 1, 1),
    ]
    for args in ps:
        check(*args)
    # At the specified rational depolarizing noise evaluate both
    # formulas for the odds, using tau squared directly.
    A = F(15127, 20000)
    B = (1 - A) / 3
    H = 2 * (A**2 + 3 * B**2) - 1
    S = 4 * (3 * A * B**2 + B**3)
    tau2 = 16 * A * B**3
    odds = S * (H**2 - 4 * tau2) / (S * H + S**2 + tau2)
    assert odds == F(2238629, 100317500)
    assert A - 9 * B == F(127, 5000)
    print("Target odds", odds, "and", A - 9 * B)
    print(
        "Exact first and second moments and both witness Sylvester equations passed",
        len(ps),
        "admissible tuples",
    )
