"""Exact checks of the harmonic, filter and finite polynomial calculations."""

from fractions import Fraction as F
from itertools import pairwise
from math import comb, isqrt


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def scalar(data):
    def outer(a, b, c):
        return c * a * a, c * a * b, c * b * b

    def psd(*matrices):
        a, b, c = (sum(items) for items in zip(*matrices))
        require(a >= 0 and c >= 0 and a * c >= b * b, "two by two minor")

    e = [outer(0, 1, F(105, 16)), outer(1, -F(8, 5), F(121, 20))]
    psd(*e, outer(1, -F(5, 2), -F(7, 2)), outer(1, 0, 3))
    psd(*e, outer(0, 1, -F(105, 16)))
    psd(
        outer(F(11, 20), -5, F(721, 1000)),
        outer(1, -5, -F(21, 32)),
        outer(1, 0, F(3, 2)),
    )
    # Third angular moment test for unrestricted signs at t=16/25.
    t = F(16, 25)
    even = [outer(0, 1, F(42, 5)), outer(1, -F(3, 2), F(226, 25))]
    odd = [outer(F(9, 25), -5, F(1021, 1000)), outer(1, -1, F(1, 5))]
    psd(*even, outer(1, -F(5, 2), -7 * t), outer(1, 0, 3))
    psd(*even, outer(0, 1, -105 * t / 8))
    psd(*odd, outer(1, -5, -21 * t / 16), outer(1, 0, F(3, 2)))
    psd(*odd, outer(1, -1, -F(1, 5)))
    cut = F(53, 100)
    root_lo, root_hi = F("1.732"), F("1.7321")
    require(root_lo**2 < 3 < root_hi**2, "root three")
    m = 1 - 2 * cut / root_lo
    H = F(3, 4) - 7 * t / 64
    require(
        m > 0
        and t * t < 36 * m**3
        and t < H
        and t**2 * (1 - 2 * cut / root_hi) < (H - cut * cut) ** 2,
        "small dipole",
    )
    require(
        F(3, 4) + root_lo * cut / 2 - 21 * t / 16 > F(46, 125)
        and 35 * t / 16 == F(7, 5),
        "cost on a hemisphere",
    )
    r = 35 * t / 8 - F(2, 5)
    v = F(173, 250)
    y = (v - H) / r
    require(
        H == F(17, 25) and y == F(1, 200) and y * 64 / 9 == F(8, 225),
        "spherical phase constraint",
    )
    B = [32 * 33 - j * (j + 1) for j in range(32)]
    norm = sum((2 * j + 1) * b * b for j, b in enumerate(B))
    ratio = F(2 * sum((j + 1) * a * b for j, (a, b) in enumerate(pairwise(B))), norm)
    require(ratio == F(1054, 1057), "degree-62 filter")
    y = (v * ratio**2 - H) / r
    require(y > F(".0033656") and y * 64 / 9 > F(".02393"), "1024 axes")
    require(F(data["meridian_slack"]) == F(1, 1024), "strict price")
    require((F(3, 4) - F(7, 128) - F(1, 2)) * 6 == F(75, 64), "large first moment")
    require(
        F(27, 25) ** 2 < F(75, 64) and F(27, 25) - F(3, 2) * F(".3825") > F(1, 2),
        "field slope",
    )
    require(
        (F(".5") + F(".8") * F(".6") ** 2) * F(".6") > F(105, 128) * F(".8") ** 3,
        "root height",
    )
    require(F(3, 2) * (1 - F(".22") ** 2 / (2 * F(".6175") ** 2)) > F("1.4"), "P floor")
    require(
        F(".22") / F(".6175") < F(".357")
        and F(".357") ** 2 < F(".12") * (1 + F(".357") ** 2),
        "X bound",
    )
    require(
        F("1.4") * F(".23") > F(".32") and F("1.5") * F(".255") == F(".3825"), "alpha"
    )
    require((F(".8") + F(".82") * F(".88")) / 2 >= F(".76"), "curvature reserve")
    # The derivative in the comparison at the critical point.
    v = F(1, 4)
    a = 1 - F(3, 2) * v
    j = 1 / (2 * a)
    dv = F(3, 4) / a**2
    m = 1 / (2 * a**2)
    j2 = -F(3, 8) * ((1 + v) / a**4 + 1 / a**3)
    z = (-6 * m / 5 - v * j2) / (j + v * dv)
    t2 = F(3, 7) * (-m - (j2 + dv * z) / j)
    excess = (F(35, 8) * j**2 + F(7, 64) * 12 * m) / (2 * t2)
    require(
        j + v * dv == F(32, 25) and z == -F(3, 10) and t2 == F(78, 35),
        "transition series",
    )
    require(
        excess == F(196, 195) and excess * F(2, 15) * F(15, 14) ** 2 == F(2, 13),
        "excess",
    )


def first(data):
    # Build the unscaled polynomial by the Chebyshev recurrence.
    coeff = data["Chebyshev"]
    n = 2 * len(coeff) - 1
    x = [0] * (n + 1)
    prev = [1] + [0] * n
    cur = [0, 1] + [0] * (n - 1)
    for i in range(1, n + 1):
        if i % 2:
            x = [a + b * coeff[i // 2] for a, b in zip(x, cur)]
        prev, cur = cur, [2 * a - b for a, b in zip([0] + cur[:-1], prev)]

    def moment(r):
        return sum(F(c, 200 * (k + r + 1)) for k, c in enumerate(x))

    f1 = -F(1, 16)
    f3 = F(331, 1024)
    score = 7 * f3 * (5 * moment(3) - 3 * moment(1)) / 2 - abs(3 * f1 * moment(1))
    # Exact change from powers to degree-n Bernstein controls on [0,1].
    row = [
        sum(F(x[j] * comb(i, j), comb(n, j)) for j in range(i + 1))
        for i in range(n + 1)
    ]

    def enclose(row, depth):
        if max(map(abs, row)) <= 200:
            return 1
        if depth >= 18:
            raise ArithmeticError("Chebyshev range")
        l, r = [], []
        while row:
            l.append(row[0])
            r.append(row[-1])
            row = [(a + b) / 2 for a, b in pairwise(row)]
        return enclose(l, depth + 1) + enclose(r[::-1], depth + 1)

    count = enclose(row, 0)
    b = data["filter"]
    mu = F(
        2 * sum((i + 1) * b[i] * b[i + 1] for i in range(15)),
        sum((2 * i + 1) * v * v for i, v in enumerate(b)),
    )
    print("Polynomial I passed with", count, "Bernstein intervals.")
    return score, mu


def second(data):
    # The even Chebyshev moment is 1/(1-n²) on [0,1].
    coeff = data["Chebyshev"]

    def moment(j):
        return sum(
            F(v, 400 * (1 - (2 * i + 1 + k) ** 2))
            for k in (j, -j)
            for i, v in enumerate(coeff)
        )

    a, b = moment(1), moment(3)
    score = 7 * F(331, 1024) * (3 * a + 5 * b) / 8 - F(3, 16) * abs(a)
    # Nodes theta=i*pi/1024. Bound interpolation with |g''| in theta.
    scale = 10**24
    tab = [(0, 0)] * 513
    tab[0] = (scale, scale)
    for k in range(8, -1, -1):
        for j in range(1 << k, 512, 1 << (k + 1)):
            r = 2 * j
            l, h = tab[min(r, 1024 - r)]
            if r > 512:
                l, h = -h, -l
            tab[j] = (
                isqrt((scale + l) * scale // 2),
                1 + isqrt((scale + h) * scale // 2),
            )

    def bounds(j):
        j %= 2048
        j = min(j, 2048 - j)
        l, h = tab[min(j, 1024 - j)]
        return (l, h) if j <= 512 else (-h, -l)

    peak = 0
    for j in range(513):
        u = v = 0
        for i, c in enumerate(coeff):
            lo, hi = bounds((2 * i + 1) * j)
            u += min(lo * c, hi * c)
            v += max(lo * c, hi * c)
        peak = max(peak, abs(u), abs(v))
    curvature = sum(abs(c) * (2 * i + 1) ** 2 for i, c in enumerate(coeff))
    require(
        F(peak, scale) + curvature * F(1, 2 * 512**2) < 200,
        "trigonometric interpolation",
    )
    # Evaluate the taper norm using ordinary polynomials.
    p = [1]
    old = []
    g = [0] * 16
    for k, ck in enumerate(data["filter"]):
        for j, x in enumerate(p):
            g[j] += (2 * k + 1) * ck * x
        old, p = (
            p,
            [F((2 * k + 1) * x - k * y, k + 1) for x, y in zip([0] + p, old + [0, 0])],
        )

    def integrate(k):
        return sum(
            F(a * b, i + j + k + 1)
            for i, a in enumerate(g)
            for j, b in enumerate(g)
            if (i + j + k) % 2 == 0
        )

    print("Polynomial II passed on 512 trigonometric intervals.")
    return score, integrate(1) / integrate(0)
