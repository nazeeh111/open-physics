"""Construct both rational versions of the prescribed-degree reduction."""

import json
from argparse import ArgumentParser
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from part_check import FORMAT, components, need, power, read, verify


def calibrate(p, eps):
    """Two rational bisections. Work stays independent of subset-sum search."""
    L, r, m = 10000 * p * p, 2 * p, 4 * p + 1
    g = 1 - F(1, 100 * p)
    alpha, beta = 4 * g / 3, 5 * g / 3 - 1
    target = 1 + eps / 8
    bits = eps.denominator.bit_length() + L.bit_length() + 48

    def estimate(delta):
        v = 3 * g * delta
        # Compare the cleared log derivative at a rational y=i/d.
        # Coefficients for the anchors share denominator 3*g.denominator.
        c = 3 * g.denominator
        a, b = 4 * g.numerator, 5 * g.numerator - c
        z = v.numerator - v.denominator
        count = bits - 20
        d = (1 << count) * 100 * p
        i, j = 0, 1 << count
        while j - i > 1:
            h = (i + j) // 2
            A = c * d * d - a * d * h + b * h * h
            B = A + 2 * a * d * h
            N = v.denominator * d * d + z * h * h
            sign = (
                (L - r) * (-a * d + 2 * b * h) * B * N
                + (L - r + p - 1) * (a * d + 2 * b * h) * A * N
                + p * 2 * z * h * A * B
            )
            if sign > 0:
                i = h
            else:
                j = h
        u, t = F(i, d), F(j, d)
        M = (1 + beta * u * u) ** 2 - (alpha * u) ** 2
        factor = (
            3
            * g**m
            * delta**p
            * (1 + alpha * u + beta * u * u) ** (p - 1)
            * (1 + (v - 1) * u * u) ** p
        )
        low, high = power(M, L - r, bits)
        low *= factor
        high = high * factor + 40 * L * (t - u)
        need(high - low < eps / 1000, "calibration arithmetic too coarse")
        return low, high, [str(u), str(t)]

    lo, hi = 1 - F(2, p), 1 - F(1, 4 * p)
    for _ in range(bits):
        delta = (lo + hi) / 2
        bottom, top, box = estimate(delta)
        if 1 + eps / 9 <= bottom and top <= 1 + eps / 7:
            return delta, box
        if top < target:
            lo = delta
        else:
            need(bottom > target, "rounding ambiguity")
            hi = delta
    raise ArithmeticError("calibration did not finish")


def build(numbers):
    p, w, eps = components(numbers)
    delta, box = calibrate(p, eps)
    L = 10000 * p * p
    n = 2 * L + 2 * p
    g = 1 - F(1, 100 * p)
    beta = 5 * g / 3 - 1
    a = 2 * g / (3 * beta)
    h = 1 / beta - a * a
    types = [[str(x), str(h), L] for x in (a, -a)]
    for i, z in enumerate(w, 1):
        pert = eps * z + eps**2 * F(2 * i - 2 * p - 1, 2 * p)
        types.append(["0", str(1 / (3 * g * delta * (1 + pert) - 1)), 1])
    scale = 1 << (10000 * n * p * eps.denominator**2).bit_length()

    def height(x):
        raw = F(x) * scale**2
        bottom = isqrt(raw.numerator // raw.denominator)
        return str(F(bottom + int(bottom * bottom < raw), scale))

    doc = {
        "format": FORMAT,
        "m": 4 * p + 1,
        "n": n,
        "delta": str(delta),
        "interval": box,
        "quadratics": types,
        "heights": [height(y) for _, y, _ in types],
    }
    verify(numbers, doc)
    return doc


def save(path, doc):
    data = (json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n").encode()
    with path.open("xb") as f:
        f.write(data)
    need(read(path) == doc, "record changed")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    save(args.output, build(read(args.input)))
