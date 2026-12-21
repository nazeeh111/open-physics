"""Fixed-point rational spiral data for the spherical-harmonics comparison."""

from math import isqrt
from fractions import Fraction as F
from array import array
from pathlib import Path
import json

N = 49152
t = F(257201160821665, 10**14)
ux, uy = (1 - t * t) / (1 + t * t), -2 * t / (1 + t * t)
import sys


def matrix():
    x, y, z, s = [215768364866, -238897006723, -497334730738, 805624229094]
    b = x * x + y * y + z * z + s * s
    m = [
        [b - 2 * (y * y + z * z), 2 * (x * y - s * z), 2 * (x * z + s * y)],
        [2 * (x * y + s * z), b - 2 * (x * x + z * z), 2 * (y * z - s * x)],
        [2 * (x * z - s * y), 2 * (y * z + s * x), b - 2 * (x * x + y * y)],
    ]
    for i, a in enumerate(m):
        for j, c in enumerate(m):
            assert sum(u * v for u, v in zip(a, c)) == b * b * (i == j)
    return m, b


def coords(shift=58):
    W = 1 << 96
    P = 1 << shift
    m, b = matrix()
    rr, ii = W, 0
    c, d = int(ux * W), int(-uy * W)
    for j in range(N):
        a = N - (2 * j + 1)
        z = a * W // N
        s = isqrt((N * N - a * a) * W * W // (N * N))
        cur = (s * rr // W, s * ii // W, z)
        yield [p * P // W for p in cur] + [
            sum(t * u for t, u in zip(row, cur)) * P // (W * b) for row in m
        ]
        rr, ii = (rr * c - ii * d) // W, (rr * d + ii * c) // W


def coeffs(shift=58, L=70):
    P = 1 << shift
    for l in range(1, L + 1):
        yield isqrt((2 * l + 1) * P * P)
        yield isqrt(2 * (2 * l + 1) * P * P)
        for m in range(l + 1):
            yield isqrt((l + m) * (l + m - 1) * P * P) // (2 * l)
            yield isqrt((l * l - m * m) * P * P) // l
            yield isqrt((l - m) * (l - m - 1) * P * P) // (2 * l)


def generate(work):
    data = json.loads(Path(__file__).with_name("coordinates.json").read_text())
    mods = {(i, 3 * s + j): k for s, i, j, k in data["corrections"]}
    assert len(mods) == len(data["corrections"]) == 139
    assert sys.byteorder == "little"
    with (work / "points").open("wb") as out, (work / "triples").open("wb") as pts:
        a = array("q", coeffs())
        b = array("i")
        assert a.itemsize == 8 and b.itemsize == 4
        for i, row in enumerate(coords()):
            a.extend(row)
            for j, p in enumerate(row):
                if i == 0 and j == 1:
                    assert p == 0
                else:
                    assert ((abs(p) - 2) * 10**7 >> 58) == ((abs(p) + 2) * 10**7 >> 58)
                v = (1 if p >= 0 else -1) * (abs(p) * 10**7 >> 58)
                b.append(v + mods.pop((i, j), 0))
        assert not mods and len(b) == N * 6
        a.tofile(out)
        b.tofile(pts)
    return data["weights"]
