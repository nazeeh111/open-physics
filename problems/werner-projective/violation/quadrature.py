"""Exact checks of a finite, integer matrix with 2^22 settings on each side."""

import json
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

N = 2048
Q = 2**128
START = 2**192
UNIT = 2**80
BLOCK = 2 * N
LAMP = (100000000, -67987023, 49052272, -25632610, 9223060, -1777802)


def require(b, msg):
    if not b:
        raise ValueError(msg)


def evaluate(p, h):
    # h*P_n at x=p/h. Error in the returned integers at most n(n+1)/2.
    a, b = h, p
    for j in range(1, N):
        a, b = b, ((2 * j + 1) * p * b - j * h * a) // ((j + 1) * h)
    return b, a


def coefficients():
    # Legendre moments of the square of the taper, normalized by its integral.
    v = [max(0, N - j) for j in range(N + 15)]
    norm = sum((2 * j + 1) * s * s for j, s in enumerate(v))
    require(6 * norm == N * (N + 1) * (N * N + N + 1), "taper norm")
    w = [F(0)] * len(v)
    t = list(map(F, v))
    out = []
    for ell in range(11):
        h = [
            (
                (2 * ell + 1) * (j * t[j - 1] + (j + 1) * t[j + 1]) / (2 * j + 1)
                - ell * w[j]
            )
            / (ell + 1)
            for j in range(len(t) - 1)
        ] + [F(0)]
        if not ell % 2:
            out.append(sum((2 * j + 1) * v[j] * h[j] for j in range(N)) / norm)
        t, w = h, t
    require(out[0] == 1 - F(3, N * N + N + 1), "degree one moment")
    return out


def expansion(ratios):
    out = []
    for m in (1, 3, 5, 7, 9, 11):
        v = F(0)
        for l in range(m, 12, 2):
            j = (l - m) // 2
            a = F((-1) ** j * comb(l, j) * comb(2 * l - 2 * j, l), 2**l)
            v += (2 * l + 1) * F(LAMP[l // 2], 10**8) * ratios[l // 2] ** 2 * a
        out.append(v)
    return out


def angles(c):
    require(len(c) == N // 2 + 1 and c[0] == Q and c[-1] == 0, "meridian samples")
    require(all(type(x) is int and 0 <= x <= Q for x in c), "cosine range")
    # Recurse on the double angle with outward integer square roots.
    g = 1 << 224
    box = [None] * len(c)
    box[0] = (g, g)
    box[-1] = (0, 0)

    def place(k):
        if box[k] is None:
            if k <= N // 4:
                a, b = place(k * 2)
            else:
                u, v = place(N - 2 * k)
                a, b = -v, -u
            low = isqrt(g * (g + a) // 2)
            high = isqrt(g * (g + b) // 2) + 1
            box[k] = (low, high)
        return box[k]

    for i, x in enumerate(c):
        a, b = place(i)
        require((x - 1) * g <= Q * a <= Q * b <= (x + 1) * g, "longitude")


def latitudes(table):
    require(len(table) == N // 2, "positive roots")
    last = START
    h = 1 << 246
    unit = h // START
    err = N * (N + 1) // 2
    for j, row in enumerate(table):
        require(len(row) == 4 and all(type(t) is int for t in row), "root record")
        a, x, y, w = row
        require(
            0 < a - 1 < a + 1 < last and 0 < x < Q and 0 < y < Q and 0 < w < Q,
            "north chart",
        )
        last = a - 1
        p, q = (a - 1) * unit, (a + 1) * unit
        fp, g = evaluate(p, h)
        fq, _ = evaluate(q, h)
        require(fp * fq < 0 and min(abs(fp), abs(fq)) > err, "isolating endpoints")
        # |P'_{N-1}| <= N^2 by Markov's inequality.
        e = N * N * (q - p) + err
        u, v = abs(g) - e, abs(g) + e
        require(u > 0, "nonzero adjacent degree")
        require((x - 1) * h <= p * Q and q * Q <= (x + 1) * h, "vertical component")
        require(((y - 1) * h) ** 2 <= (h * h - q * q) * Q * Q, "radial lower")
        require((h * h - p * p) * Q * Q <= ((y + 1) * h) ** 2, "radial upper")
        require((w - 1) * N**3 * v * v <= Q * (h * h - q * q), "weight lower")
        require(Q * (h * h - p * p) <= (w + 1) * N**3 * u * u, "weight upper")


def entry(data, i, j):
    """Return an integer coefficient of the witness, numbered from zero."""
    if not (0 <= i < N * N and 0 <= j < N * N):
        raise IndexError("measurement number")
    a, u = divmod(i, BLOCK)
    b, v = divmod(j, BLOCK)
    _, x, y, w = data["latitude"][a]
    _, s, t, r = data["latitude"][b]
    k = abs(u - v)
    k = min(k, 2 * N - k)
    c = data["azimuth"][k] if 2 * k <= N else -data["azimuth"][N - k]
    z = Q * x * s + y * t * c
    value = sum(
        m * z**j * Q ** (3 * (11 - j))
        for j, m in zip(range(1, 12, 2), data["kernel"], strict=True)
    )
    return (UNIT * w * r * value) // Q**36


def check_data(data):
    require(set(data) == {"latitude", "azimuth", "kernel"}, "matrix tables")
    angles(data["azimuth"])
    latitudes(data["latitude"])
    b = coefficients()
    p = expansion(b)
    w = data["kernel"]
    require(
        len(w) == 6
        and all(
            type(v) is int and abs(v - u * Q) <= 1 for u, v in zip(p, w, strict=True)
        ),
        "monomial coefficients",
    )
    require(
        sum(abs(u) * 2**j for j, u in zip(range(1, 12, 2), p)) < 2**32, "kernel bound"
    )
    require(
        sum(j * abs(u) * 2 ** (j - 1) for j, u in zip(range(1, 12, 2), p)) < 2**32,
        "kernel derivative",
    )
    require(UNIT * (7 * 2**32 + 2**12) < Q, "per-entry truncation")
    n = N * N
    allowance = 2 * n * n
    quantum = UNIT * b[0] ** 2 - allowance
    classical = (UNIT * 691999) // 10**6 + allowance
    require(173 * quantum > 250 * classical, "Werner comparison")
    for i, j in [
        (0, 0),
        (1, N),
        (2 * N + 1, n - 1),
        (210948, 1407903),
        (n - 1, n - 2),
        (N * 775 + 1, 77536),
    ]:
        require(entry(data, i, j) == entry(data, j, i), "interval symmetry")
    return quantum, classical


def load():
    return json.loads(Path(__file__).with_name("matrix.json").read_bytes())


if __name__ == "__main__":
    import sys

    d = load()
    if len(sys.argv) == 3:
        print(entry(d, int(sys.argv[1]), int(sys.argv[2])))
    elif len(sys.argv) == 1:
        q, c = check_data(d)
        print(
            "settings per side",
            N * N,
            "vector lower",
            q,
            "conditional sign upper",
            c,
            "margin",
            173 * q - 250 * c,
        )
    else:
        raise ValueError("pass zero or two indices")
