"""Prepare the second reconstruction with a different phase and rotation calculation."""

from math import isqrt
from array import array
from pathlib import Path
import json
import sys

N = 49152
Q = 1 << 116
R = 1 << 176
U = 257201160821665
V = 100000000000000
ROT = (215768364866, -238897006723, -497334730738, 805624229094)


def closest(a, b):
    return (2 * a + b) // (2 * b)


def phase(a):
    c = V * V - U * U
    s = 2 * U * V
    D = V * V + U * U
    x, y = a
    return closest(x * c - y * s, D), closest(x * s + y * c, D)


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def rotate(h):
    first = cross(ROT, h)
    second = cross(ROT, first)
    d = sum(x * x for x in ROT)
    return tuple(
        a + closest(2 * (ROT[3] * b + c), d)
        for a, b, c in zip(h, first, second, strict=True)
    )


def factors():
    for l in range(1, 71):
        yield isqrt((2 * l - 1) * Q * Q // (2 * l))
        yield isqrt((2 * l + 1) * Q * Q)
        yield isqrt((4 * l + 2) * Q * Q)
        for m in range(l):
            yield isqrt((2 * l - 1) ** 2 * Q * Q // (l * l - m * m))
            yield isqrt(((l - 1) ** 2 - m * m) * Q * Q // (l * l - m * m))


def nearest(a, c):
    return (1 + isqrt((a << 52) // c)) // 2


def original():
    yield nearest(2, 1)
    for j in range(1, 26):
        yield nearest(2 * j + 1, 2 * j)
        for m in range(j):
            yield nearest(4 * j * j - 1, j * j - m * m)
            yield (
                0
                if m == j - 1
                else nearest(
                    (2 * j + 1) * ((j - 1) ** 2 - m * m), (2 * j - 3) * (j * j - m * m)
                )
            )


def prepare(work):
    assert sys.byteorder == "little"
    data = json.loads(Path(__file__).with_name("coordinates.json").read_text())
    changes = {(s, i, j): d for s, i, j, d in data["corrections"]}
    assert len(changes) == 139
    phase0 = (R, 0)
    with (work / "independent").open("wb") as f:
        for v in factors():
            f.write(v.to_bytes(16, "little", signed=True))
        array("q", original()).tofile(f)
        for j in range(N):
            z = N - 1 - 2 * j
            a = isqrt((N * N - z * z) * R * R)
            h = tuple(closest(t * a, R * N) for t in phase0) + (closest(z * R, N),)
            phase0 = phase(phase0)
            for s, pt in enumerate((h, rotate(h))):
                t3 = array("i")
                for j0, t in enumerate(pt):
                    assert (j == 0 and s == 0 and j0 == 1 and t == 0) or (
                        abs(t) * 10**7 - 10**37
                    ) // R == (abs(t) * 10**7 + 10**37) // R
                    t3.append(
                        (1 if t >= 0 else -1) * (abs(t) * 10**7 // R)
                        + changes.pop((s, j, j0), 0)
                    )
                    f.write(closest(t * Q, R).to_bytes(16, "little", signed=True))
                t3.tofile(f)
        assert not changes


if __name__ == "__main__":
    prepare(Path("."))
