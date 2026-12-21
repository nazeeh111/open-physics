"""Rational projection bounds for the leading blocks of degrees three through fifteen."""

from math import factorial as fact
from fractions import Fraction as Q
from payoff import DEG, require, sqrt_upper

PLUS = (0, 332, 322, 261, 225, 190, 164, 141)
OTHER = (0, 1144, 1111, 913, 793, 677, 586, 508)
ERR = (0, 8, 15, 25, 45, 70, 95, 130)
D = Q(11, 4)


def gaunt(l, k):
    return Q(
        (2 * l + 1) ** 2 * fact(l + k) ** 2 * fact(2 * k) ** 2 * fact(2 * l - 2 * k),
        fact(l - k) ** 2 * fact(k) ** 4 * fact(2 * l + 2 * k + 1),
    )


def targets():
    for i, l in enumerate(DEG):
        if i == 0:
            continue
        if l >= 17:
            yield i, i, 0, 0
            continue
        if l >= 7:
            yield i, i, 0, PLUS[i]
        for j, t in enumerate(DEG):
            if i == j:
                continue
            yield i, j, -1, OTHER[i]
            yield i, j, 1, PLUS[i] if t <= 3 * l else OTHER[i]


def proof(cells=2400):
    E = Q(18, 100000)
    for i in range(1, 8):
        l = DEG[i]
        d = 2 * l + 1
        a = Q(ERR[i], 10**6)
        b = Q(51, 50) * a
        e = Q(25, 100000) if l <= 5 else Q(28, 10000)
        require(2 * PLUS[i] < OTHER[i])
        g = min(gaunt(l, k) for k in range(1, l + 1))
        low = Q(1)
        for j in range(cells):
            p = Q(cells + 2 * j, 3 * cells)
            u = d * Q(cells + 2 * j + 2, 3 * cells)
            r2 = g * (p * p + (1 - p) ** 2 / 2 - Q(1, d))
            m = sqrt_upper(r2, 46) - Q(1, 1 << 46) - a * (u - 1)
            require(m > 0 and (m + a * (u - 1)) <= Q(51, 50) * m)
            t = sqrt_upper(u, 46)
            # The two leakage estimates and the scalar Schur comparison.
            if l <= 5:
                require((Q(121, 10**6) + Q(105, 10**6)) * Q(51, 50) <= e)
            else:
                require(
                    Q(121, 10**6)
                    + Q(750, 10**6)
                    + Q(11, 100000) * Q(51, 50) * sqrt_upper(Q(265))
                    <= e
                )
            h = b + E * t
            require(m > 2 * h and m * m <= u)
            beta = D * m * m / (D + u - m * m + 2 * h * m)
            loss = beta - (2 * E + b + e * t) * m - u * E * E
            low = min(
                low,
                loss / (1 + D + beta) - Q(PLUS[i], 10000),
                loss / (1 + beta) - Q(OTHER[i], 10000),
            )
        print("Leader", l, "margin in the rank tests", float(low), flush=True)
        require(low > Q(13, 100000), ("insufficient rank bound", l))


if __name__ == "__main__":
    proof()
