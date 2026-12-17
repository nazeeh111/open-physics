"""Independent Legendre grid evaluation with error from a rounded recurrence."""

from fractions import Fraction as F

import reverse
from square import multipliers

T = 10**32
M = 2048


def points():
    # pi=4*(atan(1/2)+atan(1/3)). Both 80-term partial sums underestimate.
    pi = 0
    for n in (2, 3):
        pi += 4 * sum(
            (-1) ** j * (T // ((2 * j + 1) * n ** (2 * j + 1))) for j in range(80)
        )
    assert 3 * T < pi < 315 * T // 100
    for j in range(M + 1):
        x = j * pi // (2 * M)
        z = w = T
        for p in range(1, 45):
            w = w * x * x // (T * T * 2 * p * (2 * p - 1))
            z += (-1) ** p * w
        assert 0 <= x <= 2 * T
        yield min(T, max(0, z))


def verify(data, table):
    w = data["weights"]
    k = data["K"]
    assert (
        k == 512
        and len(w) == len(table)
        and min(w) > 0
        and all(len(row) == k for row in table)
    )
    num = [
        sum(x * y for x, y in zip(w, row, strict=True))
        for row in zip(*table, strict=True)
    ]
    den = reverse.S**2 * sum(w)
    slope = F(data["slope"], 10**14)
    assert slope == F("0.69433543443027")
    a = []
    for j, (v, (lo, hi, d)) in enumerate(zip(num, multipliers(k), strict=True)):
        lower = F(min(v * lo, v * hi), d * den) - (slope if not j else 0)
        upper = F(max(v * lo, v * hi), d * den) - (slope if not j else 0)
        z = T * lower // 1
        assert z <= T * upper <= z + 10**6
        a.append(z)
    assert sum(map(abs, a)) < T
    b = sum(abs(z) * (j + 1) * (2 * j + 1) for j, z in enumerate(a))
    assert b < 2 * T
    top = 0
    for x in points():
        old, y = T, x
        value = y * a[0]
        for j in range(1, k):
            n = 2 * j
            u = ((2 * n - 1) * x * y - (n - 1) * T * old) // (n * T)
            old, y = u, ((2 * n + 1) * x * u - n * T * y) // ((n + 1) * T)
            value += a[j] * y
        top = max(top, abs(value))
    # 10^-19 covers all input truncations and scalar recurrence errors.
    extra = F(1, 10**19)
    delta = F(k, 1 << 40)
    bound = F(top, T**2) + F(10 * b, 32 * M * M * T) + extra + 2 * delta + delta**2
    print(
        "Legendre check in units of 10^-15",
        "mesh",
        -(-top * 10**15 // (T * T)),
        "total",
        -(-bound * 10**15 // 1),
        flush=True,
    )
    assert bound < F("0.0010485")
    return bound
