"""Integer vector payoffs and enclosures on normalized unit directions."""

from fractions import Fraction as Q
from pathlib import Path
from math import isqrt
from hashlib import sha256

N = 49152
DEG = (1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 25)
D = 265
B = 1 << 15
SCALE = (N * B) ** 2
WEIGHT = (
    10000000,
    -6795963,
    4889024,
    -2512732,
    828163,
    -66385,
    -94595,
    47987,
    -17282,
    -13519,
    -1155,
)
UNIT = SCALE * WEIGHT[0]
BLOCKS = tuple(t for t, l in enumerate(DEG) for _ in range(2 * l + 1))
K = [Q(k, 10**7) for k in WEIGHT]
DIGEST = (
    "709093eaef839cba1f74b23f045e36bac36cdaeaddede69918fc406f3f85983b",
    "a24827cdd6e1fe27cfc0f3f0d8a230fc5cd9938f51cd63773a8c89d22631b93d",
)


def require(b, why="failed comparison"):
    if not b:
        raise ValueError(why)


def sqrt_upper(z, n=60):
    r = isqrt((z.numerator << (2 * n)) // z.denominator)
    return Q(r + 1, 1 << n)


def dotted(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def extend(x):
    return [x[i] for i in BLOCKS]


def money(x, y, offset, denom):
    v = [Q() for _ in DEG]
    for h, a, b in zip(BLOCKS, x, y, strict=True):
        v[h] += Q(dotted(a[offset : offset + 3], b[offset : offset + 3]), denom**2)
    return v


def vectors(work):
    for tag, sig in zip(("left", "right"), DIGEST, strict=True):
        require(sha256((work / tag).read_bytes()).hexdigest() == sig, tag)
    data = [
        list(map(int, line.split())) for line in (work / "Q").read_text().splitlines()
    ]
    require(len(data) == 2 * D and all(len(row) == 7 for row in data))
    x, y = data[:D], data[D:]
    balls = money(x, y, 0, 10**7)
    score = dotted(WEIGHT, balls)
    require(score == Q(81064770916460246414758987052063494053, 3125000000000))
    u = money(x, y, 3, 1 << 45)
    value = dotted(WEIGHT, u)
    err = 0
    for h, a, b in zip(extend(WEIGHT), x, y, strict=True):
        u0, v0 = a[6], b[6]
        err += abs(h) * sum(
            abs(x0) * v0 + abs(y0) * u0 + u0 * v0
            for x0, y0 in zip(a[3:6], b[3:6], strict=True)
        )
    err = Q(err, 1 << 90)
    require(
        value - err > 25940730591867787400453026
        and value + err < 25940730591872211090376772,
        "unit integer bounds",
    )
    print("Printed score", score)
    print(
        "Normalized unit score in matrix units",
        (value - err).__floor__(),
        (value + err).__ceil__(),
    )
    print("Unit score / scale", float(value / UNIT), "error at most", float(err / UNIT))
    return balls, value - err, value + err


if __name__ == "__main__":
    vectors(Path("."))
