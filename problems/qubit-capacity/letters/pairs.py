"""Enclose two singular values for every pure pair input and cross-check on physical matrices."""

from fractions import Fraction as F
from math import cos, pi, sin, sqrt
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("graphs.py")))
T, S, factors = (helpers[key] for key in ("T", "S", "factors"))


def bounds(l, h, weighted, t=T):
    r, p = (1 + t) / 2, (1 - t) / 2
    m, w = (1 + t * t) / 2, r * p
    amin, amax = (m + t * l) / 2, (m + t * h) / 2
    bmin, bmax = (m - t * h) / 2, (m - t * l) / 2
    assert min(amin, bmin, l) > 0

    def f(x):
        if weighted == "transition":
            return 1 / (1 + x)
        return F(factors(x.denominator, x.numerator)[weighted], S)

    u = (1 + h) * (h + t) / (2 * (1 + t) * l)
    un = (1 - l) * (h - t) / (2 * (1 + t) * l)
    v = (1 - l) * (h + t) / (2 * (1 - t) * l)
    vn = (1 + h) * (h - t) / (2 * (1 - t) * l)
    odd = (r * t) ** 2 * (u * f(w / amax) / amin + un * f(w / bmax) / bmin)
    odd += (p * t) ** 2 * (v * f(amin / w) + vn * f(bmin / w)) / w
    diag = t**2 * (1 - l * l) * (h * h - t * t) / (l * l)
    even = diag * f(F(1)) * (1 / amin + 1 / bmin) / 4
    even += (
        t**4
        * (
            (1 / l + 1) ** 2 * f(bmin / amax) / amin
            + (1 / l - 1) ** 2 * f(amin / bmax) / bmin
        )
        / 4
    )
    return odd, even


def verify_intervals(parts):
    for weighted in (0, 1, "transition"):
        maxima = [F(0), F(0)]
        for j in range(parts):
            lo = T + (1 - T) * j / parts
            hi = T + (1 - T) * (j + 1) / parts
            vals = bounds(lo, hi, weighted)
            maxima = [max(x, y) for x, y in zip(maxima, vals)]
        print(
            parts,
            "intervals, weighted",
            weighted,
            "upper bounds",
            *[float(z) for z in maxima],
        )
        assert max(maxima) < (F(483, 1000) if weighted == "transition" else F(491, 500))


def floating_control(theta, weighted):
    """Use all sixteen physical Pauli errors without the scalar reduction."""
    t = float(T)
    c, s = cos(theta), sin(theta)
    d = sqrt(cos(2 * theta) ** 2 + t * t * sin(2 * theta) ** 2)
    alpha = sqrt(max(0, (1 + cos(2 * theta) / d) / 2))
    beta = sqrt(max(0, (1 - cos(2 * theta) / d) / 2))
    orientation = [
        [alpha, 0, 0, beta],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [-beta, 0, 0, alpha],
    ]
    vectors = [[c, 0, 0, s], [0, 1, 0, 0], [0, 0, 1, 0], [-s, 0, 0, c]]
    prob = [(1 + 3 * t) / 4] + [(1 - t) / 4] * 3

    def sign(k):
        return (-1) ** (k.bit_count() & 1)

    def matrix(v):
        raw = [[0.0] * 4 for _ in range(4)]
        for x in range(4):
            for z in range(4):
                wt = prob[(x & 1) + 2 * (z & 1)] * prob[(x >> 1) + 2 * (z >> 1)]
                for i in range(4):
                    for j in range(4):
                        raw[i ^ x][j ^ x] += (
                            wt * sign((i ^ j) & z) * v[i] * vectors[0][j]
                        )
        return [
            [
                sum(u[i] * w[j] * raw[i][j] for i in range(4) for j in range(4))
                for w in orientation
            ]
            for u in orientation
        ]

    mats = [matrix(v) for v in vectors]
    p = [mats[0][i][i] for i in range(4)]

    def phi(x):
        if weighted == "transition":
            return 1 / (1 + x)
        if weighted == 1:
            return 1 if x >= 1 else 8 / (7 + x)
        return (
            x ** (-1 / 8)
            if x >= 1
            else 2 / (1 + x)
            if x >= 1 / 7
            else (7**7 / (4**8 * x)) ** (1 / 8)
        )

    edge = F(str(d))
    odd, even = bounds(edge, edge, weighted)
    target = [
        0.5 if weighted == "transition" else 1,
        float(odd),
        float(odd),
        float(even),
    ]
    for a, A in enumerate(mats):
        for b, B in enumerate(mats):
            entry = sum(
                A[i][j] * B[i][j] * phi(p[i] / p[j]) / p[j]
                for i in range(4)
                for j in range(4)
            )
            assert abs(entry - (target[a] if a == b else 0)) < 1e-9


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify_intervals(512)
    for j in range(33):
        for weighted in (0, 1, "transition"):
            floating_control(pi * j / 128, weighted)
    print("Pauli controls passed at 33 angles including both endpoints.")
