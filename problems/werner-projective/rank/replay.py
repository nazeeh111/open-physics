"""Integer recurrence and quadratic nonnegativity tests on a second grid."""

from fractions import Fraction as F
from math import isqrt

from project import D, V

P = 10**32
S = 10**9
M = 6400
N = 320
GOAL = F(218, 100000)


def half_pi():
    return 2 * sum(
        (-1) ** j * (P // ((2 * j + 1) * b ** (2 * j + 1)))
        for b in (2, 3)
        for j in range(80)
    )


def cosine(n, d):
    x = HALF * n // d
    assert 0 <= x <= 2 * P
    t = ans = P
    for k in range(1, 45):
        t = t * x * x // ((2 * k - 1) * 2 * k * P * P)
        ans += (-1) ** k * t
    return max(0, min(P, ans))


HALF = half_pi()


def angles(data):
    # Upper and lower halves use oddness of the two approximants.
    u, v = data["coefficients"]
    for i in range(M // 2 + 1):
        t = cosine(2 * i, M)
        sine = cosine(M - 2 * i, M)
        z = isqrt(2 * sine * sine * S * S) // P
        h = k = 0
        old, y = P, t
        for n in range(1, 1024):
            if n & 1:
                h += u[n // 2] * y
                k += v[n // 2] * y
            old, y = y, ((2 * n + 1) * t * y - n * P * old) // ((n + 1) * P)
        value = t * S // P
        f = h * S // (P * D)
        g = k * S // (P * D)
        yield value, z, f, g
        if i != M // 2:
            yield -value, z, -f, -g


def scaled(t):
    assert S * t % 1 == 0
    return int(S * t)


def test(row, table, xs):
    low, high, mid, slope, c, d, weight, beta, penalty = row
    radius = max(high - mid, mid - low)
    # Constant multiplier when clearing denominators is 12*N*S^4.
    base = F(1, 3) - slope / 5 + (mid**2 - radius**2) * (1 + 2 * penalty) / 4
    base -= penalty * (4 + penalty) / 6 + GOAL
    base *= 12 * N * S**4
    assert base.denominator == 1
    a, k, c, d, g, b, l, v = map(scaled, (mid, slope, c, d, weight, beta, penalty, V))
    outer = []
    for j, x in enumerate(xs):
        outer.append((x, int(base) + 12 * x * S * (N * k * x + g * S * j)))
    factor = 12 * N
    center = (S // 2 + l) * a * S
    den = 4 * l * S
    inside = 0
    count = 0
    for t, z, left, right in table:
        angular = factor * (S * (c * left + d * right) - g * v * t)
        square = factor * (t * S) ** 2
        shift = b * t
        edge = 2 * l * S * z
        floor = factor * l * S * z**2
        for x, tau in outer:
            value = tau + angular * x - square
            m = abs(center - shift * x)
            # Endpoints. Check the vertex whenever it is in range.
            assert value + floor >= factor * m * z
            if m <= edge:
                assert den * value >= factor * m**2
                inside += 1
            count += 1
    assert count == (M + 1) * (N + 1)
    return inside


def check(data, rows):
    import parameters

    assert 3 * P // 2 < HALF < 2 * P
    table = list(angles(data))
    xs = [cosine(N - j, N) * S // P for j in range(N + 1)]
    assert len(table) == M + 1 and 0 <= xs[0] <= 1 and xs[-1] == S
    assert all(abs(f - 9 * t) * 1000 < 4198 * S for t, z, f, w in table)
    assert F("4.198") + parameters.charges(M, N) < F("4.20")
    print("Legendre grid linear comparison below 4.198.", flush=True)
    for j, r in enumerate(rows, 1):
        count = test(r, table, xs)
        print("Legendre grid", j, "interior vertex comparisons", count, flush=True)
    parameters.report(M, N, GOAL)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    import parameters
    import project

    data = project.read()
    rows = parameters.read()
    parameters.comparisons(data, rows)
    check(data, rows)
