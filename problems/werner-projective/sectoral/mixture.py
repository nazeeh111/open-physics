"""Separate enclosures of the sharp two-moment obstruction."""

from fractions import Fraction as F


def primary():
    from curve import enclose, sample

    w = F(".48127801476365")
    v = F(".1837729921322635")
    dw = F(1, 10**13)
    a, b, c, d = w - dw, w + dw, v - dw, v + dw
    n = 512
    r = F(7, 64)
    target = F(173, 250)

    def bracket(l, u, x, y):
        _, qm, jm = sample(u, x, n)
        _, qp, jp = sample(l, y, n)
        _, _, kl = sample(l, x, n)
        _, _, kr = sample(u, y, n)
        if not (
            x * kl[1] < 8 * qm[0] / 35
            and y * kr[0] > 8 * qp[1] / 35
            and jm[0] > 0
            and jp[0] > 0
        ):
            raise ArithmeticError("stationary bracket")

    def bounds(l, u, x, y):
        bracket(l, u, x, y)
        p, q, j = enclose(l, u, x, y, n)
        if min(p[0], q[0], j[0]) <= 0:
            raise ArithmeticError("moment signs")
        low = q[0] ** 2 / 7 - F(35, 8) * (u * j[1]) ** 2
        high = q[1] ** 2 / 7 - F(35, 8) * (l * j[0]) ** 2
        if not low <= high < 0:
            raise ArithmeticError("third moment sign")
        return (
            (p[0] ** 2 / 3, p[1] ** 2 / 3),
            (low, high),
            (8 * p[0] / (35 * j[1]), 8 * p[1] / (35 * j[0])),
        )

    for side, z in [(-1, a), (1, b)]:
        y = v - side * F(242, 10**16)
        x0, y0 = y - F(2, 10**15), y + F(2, 10**15)
        if not c <= x0 <= y0 <= d:
            raise ArithmeticError("inner box")
        P, T, _ = bounds(z, z, x0, y0)
        delta = [r * (P[i] - target) - (F(3, 4) - target) * T[1 - i] for i in range(2)]
        if not (delta[0] > 0 if side < 0 else delta[1] < 0):
            raise ArithmeticError(("crossing", side, [float(t) for t in delta]))
    _, T, t = bounds(a, b, c, d)
    L, U = (r / (r - y) for y in T)
    if not (
        F(".367892968077") < L <= U < F(".367892968079")
        and F(".674548121189") < t[0] <= t[1] < F(".674548121192")
    ):
        raise ArithmeticError(
            ("two moment box", float(L), float(U), float(t[0]), float(t[1]))
        )
    print(
        "First mixture, probability scaled by 10^15",
        L * 10**15 // 1,
        U * 10**15 // 1 + 1,
        flush=True,
    )
    return L, U


def alternative():
    from roots import point, rectangle

    a = F(".48127801476360")
    b = F(".48127801476370")
    c = F(".18377299213220")
    d = F(".18377299213233")
    n = 175

    def verify(l, h, u, v):
        A = point(l, u, n)
        B = point(l, v, n)
        C = point(h, u, n)
        D = point(h, v, n)
        if 35 * u * A[-1] >= 8 * C[2] or 35 * v * D[-2] <= 8 * B[3]:
            raise ArithmeticError("parameter bounds")
        p, P, q, Q, j, J = rectangle(l, h, u, v, n)
        if not (0 < p <= P and 0 < q <= Q and 0 < j <= J):
            raise ArithmeticError("moment intervals")
        # Use -64 times the third moment, and interpolate towards the pole signs.
        s = 280 * (l * j) ** 2 - 64 * Q**2 / 7
        S = 280 * (h * J) ** 2 - 64 * q**2 / 7
        if not 0 < s <= S:
            raise ArithmeticError("mixture weights")
        L, U = 7 / (7 + S), 7 / (7 + s)
        lo = U * p * p / 3 + (1 - U) * F(3, 4)
        hi = L * P * P / 3 + (1 - L) * F(3, 4)
        if P >= F(3, 2):
            raise ArithmeticError("dipole")
        return lo, hi, L, U, 8 * p / (35 * J), 8 * P / (35 * j)

    left = verify(a, a, F(".1837729921322750"), F(".1837729921322762"))
    right = verify(b, b, F(".1837729921322508"), F(".1837729921322520"))
    if not 250 * right[1] < 173 < 250 * left[0]:
        raise ArithmeticError(
            ("visibility", float(right[1] - F(173, 250)), float(left[0] - F(173, 250)))
        )
    _, _, l, h, s, t = verify(a, b, c, d)
    if not (
        367892968077 < 10**12 * l <= 10**12 * h < 367892968079
        and 674548121189 < 10**12 * s <= 10**12 * t < 674548121192
    ):
        raise ArithmeticError("cubic mixture")
    print(
        "Second mixture, probability scaled by 10^15",
        l * 10**15 // 1,
        h * 10**15 // 1 + 1,
        flush=True,
    )
    return l, h
