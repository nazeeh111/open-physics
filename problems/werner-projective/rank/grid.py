"""Uniform comparison by half-angle bounds, cosine expansion and a scalar maximum."""

from fractions import Fraction as F
from math import comb, isqrt

from angles import U, trigs
from project import D, K, V

S = 10**12
M = 8192
N = 256


def integer(x):
    assert x * S % 1 == 0
    return int(x * S)


def floor_cos(pair):
    lo, hi = pair
    assert 0 <= hi - lo and (hi - lo) * 10**16 < U
    return lo * S // U


def cosine_coefficients(row):
    central = [comb(2 * j, j) for j in range(2 * K)]
    common = 4 ** (2 * K - 1)
    exact = [0] * K
    for j, v in enumerate(row):
        n = 2 * j + 1
        m = 2 * v * (common // 4**n)
        for p in range(j + 1):
            exact[j - p] += m * central[p] * central[n - p]
    assert sum(exact) == common * sum(row)
    c = [x * U // (common * D) for x in exact]
    assert sum(map(abs, c)) < 22 * U
    assert K * 10**16 < U
    return c


def tables(data):
    a, b = [cosine_coefficients(c) for c in data["coefficients"]]
    cs, sn = trigs(M)
    ang = [cs(i) for i in range(2 * M)]
    assert max(hi - lo for lo, hi in ang) * 10**16 < U
    cos = [lo for lo, _ in ang]
    rows = []
    for i in range(M // 2 + 1):
        t = floor_cos(ang[i])
        lo, hi = sn(i)
        assert 0 <= lo <= hi and (hi - lo) * 10**16 < U
        z = isqrt(2 * lo**2 * S**2) // U
        wa = wb = 0
        for j, (c, e) in enumerate(zip(a, b, strict=True)):
            y = cos[(i * (2 * j + 1)) % (2 * M)]
            wa += c * y
            wb += e * y
        p = wa * S // (U * U)
        q = wb * S // (U * U)
        rows.append((t, z, p, q))
        if i != M // 2:
            rows.append((-t, z, -p, -q))
    xs = [floor_cos(sn(j * (M // (2 * N)))) for j in range(N + 1)]
    assert M % (2 * N) == 0 and xs[0] == 0 and xs[-1] == S
    assert len(rows) == M + 1 and all(0 <= x <= S for x in xs)
    return rows, xs


def entry(row, tables):
    # Every main expression is compared in units of S^-4.
    low, high, mid, coef, p, q, g, b, l = row
    r = (1 + 2 * l) / 4
    const = (
        F(1, 3)
        + r * (mid**2 - max(mid - low, high - mid) ** 2)
        - 2 * l / 3
        - l * l / 6
        - coef / 5
    )
    offset = const * S**4 // 1
    a, k, i, j, g, b, l, v = map(integer, (mid, coef, p, q, g, b, l, V))
    base = (S // 2 + l) * a * S
    factor = 4 * l * S
    grid, xs = tables
    cc = [offset + k * x * x * S + g * x * y * S * S // N for y, x in enumerate(xs)]
    cols = list(zip(xs, cc, strict=True))
    worst = S**4
    for t, z, h, w in grid:
        L = (i * h + j * w) * S - g * t * v
        loss = t * t * S * S
        slope = b * t
        cap = factor * z // 2
        root = l * S * z * z
        for x, c in cols:
            m = abs(base - slope * x)
            # Maximum of m*u - lambda*u^2, for |u|<=sqrt(2)*sin(theta).
            penalty = m * z - root if m >= cap else (m * m + factor - 1) // factor
            trial = c + x * L - loss - penalty
            worst = min(worst, trial)
    return F(worst, S**4)


def check(data, rows):
    import parameters

    tab = tables(data)
    absolute = F(max(abs(f - 9 * t) for t, z, f, w in tab[0]), S)
    assert absolute < F("4.198")
    assert absolute + parameters.charges(M, N) < F("4.20")
    print(
        "Cosine grid maximum for the linear comparison in 10^-9 units, rounded up",
        -(-absolute * 10**9 // 1),
        flush=True,
    )
    margins = []
    for i, row in enumerate(rows, 1):
        value = entry(row, tab)
        margins.append(value)
        print("Cosine grid", i, "floor in 10^-9 units", value * 10**9 // 1, flush=True)
    parameters.report(M, N, min(margins))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    import parameters
    import project

    data = project.read()
    rows = parameters.read()
    parameters.comparisons(data, rows)
    check(data, rows)
