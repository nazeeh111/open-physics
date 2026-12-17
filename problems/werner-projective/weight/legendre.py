"""Second uniform bound by a rounded Legendre recurrence and direct cubic evaluation."""

from fractions import Fraction as F
import reverse
from square import multipliers

T = 10**32
M = 8192


def points():
    # pi=4*(atan(1/2)+atan(1/3)).
    pi = 0
    for n in (2, 3):
        pi += 4 * sum(
            (-1) ** j * (T // ((2 * j + 1) * n ** (2 * j + 1))) for j in range(80)
        )
    assert 3 * T < pi < 315 * T // 100
    for j in range(M // 2 + 1):
        x = j * pi // M
        z = w = T
        for p in range(1, 45):
            w = w * x * x // (T * T * 2 * p * (2 * p - 1))
            z += (-1) ** p * w
        assert 0 <= x <= 2 * T
        yield min(T, max(0, z))


def verify(data, table):
    w = data["weights"]
    k = data["K"]
    assert k == 512 and len(w) == len(table) and min(w) > 0
    assert all(len(row) == k for row in table)
    num = [
        sum(x * y for x, y in zip(w, col, strict=True))
        for col in zip(*table, strict=True)
    ]
    total = sum(w) + data["eight"]
    den = reverse.S**2 * total
    a = []
    for j, (v, (lo, hi, d)) in enumerate(zip(num, multipliers(k), strict=True)):
        bias = F("0.692007") if j == 0 else 0
        lower = F(min(v * lo, v * hi), d * den) - bias
        upper = F(max(v * lo, v * hi), d * den) - bias
        z = T * lower // 1
        assert z <= T * upper <= z + 10**6
        a.append(z)
    # Keep the cubic in the power basis. The angular second derivative of
    # cos(theta)^j is bounded by j using its normalized cosine expansion.
    b = [T * q * data["eight"] // (total * data["scale"]) for q in data["response"]]
    assert sum(map(abs, a + b)) < T
    curvature = sum(abs(z) * (j + 1) * (2 * j + 1) for j, z in enumerate(a))
    curvature += sum(abs(z) * i for i, z in enumerate(b))
    assert 0 < curvature * 5 < 6 * T
    best = T**2
    for x in points():
        old, y = T, x
        odd = y * a[0]
        for j in range(1, k):
            n = 2 * j
            u = ((2 * n - 1) * x * y - (n - 1) * T * old) // (n * T)
            old, y = u, ((2 * n + 1) * x * u - n * T * y) // ((n + 1) * T)
            odd += a[j] * y
        xx = x * x // T
        even = T * b[0] + xx * b[2]
        odd += x * b[1] + (xx * x // T) * b[3]
        best = min(best, even - abs(odd))
    # Covers all scalar floors, coefficient brackets and angular node errors.
    extra = F(1, 10**19)
    delta = F(k, 2**40)
    lower = (
        F(best, T**2) - F(10 * curvature, 8 * M * M * T) - extra - delta * (2 + delta)
    )
    print(
        "Legendre lower bounds in units of 10^-15",
        "grid",
        best * 10**15 // T**2,
        "after errors",
        lower * 10**15 // 1,
        flush=True,
    )
    assert lower > F(6, 10**8)
    return lower
