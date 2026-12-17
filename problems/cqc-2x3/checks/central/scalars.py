"""Verify the scalar coefficients and final comparison with rational arithmetic."""

from fractions import Fraction as F


def check(test, label):
    if not test:
        raise ValueError(label)


def times(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, r in enumerate(a):
        for j, s in enumerate(b):
            out[i + j] += r * s
    return out


def average(p):
    return sum(F(x, i + 1) for i, x in enumerate(p) if i % 2 == 0)


def scalar_lemma(delta, cost):
    s = 2 * delta**2
    a, b, c = map(F, ("0.684", "0.070", "0.0171"))
    tail = ((1 - s) ** (-2) - 1) / 5
    check(2 * (F(1, 3) + tail) <= a, "first partial")
    check(2 * (cost / 3 + tail) <= b, "second partial")
    check(8 * delta**2 / (5 * (1 - s) ** 3) <= c, "mixed partial")
    check(c**2 <= 4 * cost * (F(1, 3) - F(3, 10)) ** 2, "quadratic comparison")
    # Upper tangent to the reciprocal of M.
    h = F("0.0621")
    n = (a**2 + b**2) * delta**2
    check(4 * n <= a**2, "monotone endpoint")
    check(b * delta <= h and n <= (h + a * delta**2) ** 2, "linear part")
    check(
        (a * a + b * b / cost) * delta**2 <= F(3, 10) * (cost - h), "reciprocal support"
    )

    # Discriminant of (s^4+2)t^2 - 6t + 2s^2 - 8s + 9.
    prod = times([2, 0, 0, 0, 1], [9, -8, 2])
    prod[0] -= 9
    check(prod == times([1, -2, 1], [9, 2, -1, -4, 2]), "factorization")

    # Quartic in the factorization at s=2+r.
    def shift(p):
        q = []
        for v in reversed(p):
            q = times(q, [2, 1])
            q[0] += v
        return q

    check(min(shift([9, 2, -1, -4, 2])) >= 0, "large s")
    beta = 2 * delta**2 / (5 * (1 - delta**2)) + 2 * s * s / (1 - s)
    check(beta <= F("0.0049"), "mixed term")
    check(2 * delta**2 / 5 <= F("0.004"), "fourth power")
    print("Tangent comparisons and tail estimates checked")


def extraction(delta):
    # Coefficients by power of z, each entry a polynomial in t.
    h = [[0, 3], [F(-9, 4), 0, F(15, 4)]]
    check(
        [[average([0] * i + p) for i in range(3)] for p in h]
        == [[0, 1, 0], [-1, 0, 0]],
        "coefficient extraction",
    )
    z0, z1 = h
    g = [z0, [z1[i] + ([0] + z0)[i] for i in range(3)], [0] + z1]
    w = [F(0)] * 5
    for i, r in enumerate(g):
        for j, s in enumerate(g):
            p = times(r, s)
            check(average(([0] if (i + j) % 2 == 0 else []) + p) == 0, "parity")
            w[i + j] += average(times(p, [1, 1]))
    check(min(w) >= 0, "monotonicity")
    k = sum(v * delta**j for j, v in enumerate(w))
    check(k <= F("3.402"), "squared norm")
    print("Squared norm coefficients", *(str(x) for x in w), "maximum", k)


def final(delta, cost):
    lam, theta, eps = F(1, 5), F(1, 500), F(1, 8)
    q = F("3.402") / (1 - cost) + (1 + eps) / (1 - theta)
    check(q <= F("4.83"), "Jordan cost")
    p = (1 - theta) / 3 - 3 * lam**2 * (1 + eps) * (1 + delta**2) ** 2 / (
        4 * (1 - theta)
    )
    skew = 5 * delta**2 + F(9, 40) * (1 + 2 * delta / 3 + delta**2)
    check(p >= skew, "skew cost")
    left = theta / 2 - F("0.004") * delta**2 / 2
    check(left > 0, "reserve")
    cross = F("0.0049") / 2
    loss = (1 + 1 / eps) * delta**2 / (18 * (1 - theta))
    loss += F("0.004") + cross + (cross * delta) ** 2 / (4 * left)
    check(loss <= F("0.012"), "final loss")
    print("Jordan cost", q, "skew surplus", p - skew, "variance loss", loss)
    print("Certified coefficient for the gap in nats at least", F(1, 2000))


if __name__ == "__main__":
    delta, cost = F(1, 10), F(2, 25)
    scalar_lemma(delta, cost)
    extraction(delta)
    final(delta, cost)
