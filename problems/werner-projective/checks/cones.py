#!/usr/bin/env python3
"""Independent five-magnitude check, using a finer grid and mixed second derivatives."""

from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import factorial as fact
from itertools import product
from array import array
import json, os, subprocess, tempfile
import orders, square

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Keep assertions enabled")
U = 1 << 44
W = 1 << 49
T = 1 << 36


def divide(x, d):
    q, r = divmod(x, d)
    if r:
        raise ArithmeticError("inexact")
    return q


def laurent(K=128):
    # Return four symmetric Laurent arrays of d^r/dx^r(P_(2n+1)(sqrt(x))/sqrt(x))/r!
    # at x=(2-z-z^-1)/4. Multiplying x and differentiating commute by Leibniz.
    norm = 1 << (4 * K)
    base = [[0] * (K + 1) for _ in range(4)]
    base[0][0] = norm
    a = b = base

    def cut(b):
        return [[x] + [2 * y for y in v] for x, *v, _ in b]

    out = [cut(b)]
    for n in range(1, K):
        ag = []
        for r in range(4):
            y = b[r]
            tmp = []
            for j in range(K):
                v = divide(2 * y[j] - y[abs(j - 1)] - y[j + 1], 4) + (
                    b[r - 1][j] if r else 0
                )
                tmp.append(divide((4 * n - 1) * v - (2 * n - 1) * a[r][j], 2 * n))
            ag.append(tmp + [0])
        a = ag
        b = [
            [divide((4 * n + 1) * y - 2 * n * x, 2 * n + 1) for x, y in zip(u, v)]
            for u, v in zip(b, a)
        ]
        out.append(cut(b))
    return norm, out


def eta():
    # Machin using a separate fixed-point enclosure and power series for cos.
    R = 1 << 200

    def atan(d):
        return sum(
            (-1) ** k * (R // (d ** (2 * k + 1) * (2 * k + 1))) for k in range(65)
        )

    pi = 16 * atan(5) - 4 * atan(239)
    # Floors in pi and its tails cost < 1400 units. Use t<=4, so the
    # truncation error is < 1 unit. Horner rounding costs < cosh(4)<28
    # more, and the change in the angle costs < 1402 units by Lipschitz.
    # A total of two units at the much coarser W scale is sufficient.
    assert 5**131 > R and fact(104) > R * 4**104
    for j in range(4096):
        t = abs(2048 - j) * pi // 2048
        value = 0
        for k in range(51, -1, -1):
            value = R - t * t * value // (R * R * (2 * k + 1) * (2 * k + 2))
        yield (-value * W) // R


def feed(t):
    filt = square.multipliers(128)
    den = filt[0][-1]
    assert all(
        d == den and y - x <= F(den, 1 << 70) and abs(x + y) <= 2 * den
        for x, y, d in filt
    )
    K = 128
    h = F(173, 250) * F(9, 5)
    delta = F(K, 2**40)
    v = F(173, 250) + h * (delta * (delta + 2) + F(1, 1 << 67))
    goal = 1 + int(v * T)
    assert F(goal, T) > v
    D = 2 * den * orders.S**2
    a = [[z * (x + y) for z, (x, y, d) in zip(row, filt)] for row in t]
    # Midpoint multipliers have error <= 2^-71. The computed input
    # vectors have l1 norm <= 1+tau by the projection estimate. The
    # additional 2^-67 in the target above covers the multiplier loss.
    vals = array("q", [len(a), goal])
    cos = list(eta())
    vals.extend(cos)
    for j, k, l, r in ANCHORS:
        assert not j or (W - cos[2 * j] + 2) * 10000 <= 2 * W * l**2
        assert k == 1024 or (W - cos[2 * k] - 2) * 10000 >= 2 * W * r**2
    norm, G = laurent()
    print("Laurent series ready", flush=True)
    for j, row in enumerate(a):
        b = [[0] * K for _ in range(3)]
        for u, x in enumerate(row):
            for r, vv in enumerate(G[u][:3]):
                for k in range(u + 1 - r):
                    b[r][k] += x * vv[k]
        for r in range(3):
            vals.extend(z * U // (D * norm * 128**r) for z in b[r])
        if j % 100 == 0:
            print("series", j, flush=True)
    return vals


ANCHORS = [
    (0, 269, 0, 40),
    (461, 675, 65, 86),
    (674, 864, 86, 97),
    (863, 1024, 97, 100),
    (0, 1024, 0, 100),
]


def boxes(branch, negative, indices=(0, 0, 0, 0, 0), size=1024):
    # Rows are encoded by +/- (order + 1).
    def clip(indices, size):
        return [
            (max(i * size, a), min((i + 1) * size, b))
            for i, (a, b, _, _) in zip(indices, ANCHORS, strict=True)
        ]

    def hull(*v):
        return min(a for a, _ in v), max(b for _, b in v)

    def tests(mode):
        tail = intervals[4]
        if mode == 1:
            yield list(zip([1, 1, 1, 1, -1 if negative else 1], intervals))
            return
        assert 2 <= mode <= 8 and negative
        if mode <= 5:
            i = mode - 2
            keep = [(1, x) for j, x in enumerate(intervals[:4]) if j != i]
            pos = intervals[i]
            for r in [-2, 2]:
                if (r < 0 and pos[0] > tail[1]) or (r > 0 and pos[1] < tail[0]):
                    continue
                for z in [(1, pos), (-1, tail)]:
                    yield keep + [z, (r, hull(pos, tail))]
        else:
            i = mode - 6
            keep = [(1, x) for j, x in enumerate(intervals[:4]) if j not in [i, i + 1]]
            band = hull(tail, *intervals[i : i + 2])
            for d1, d0 in product([2, -2], [1, -1]):
                yield keep + [(d0, tail), (d1, tail), (3, band)]

    mode, *parts = branch
    assert type(mode) is int
    intervals = clip(indices, size)
    assert all(u < v for u, v in intervals)
    if mode != 0:
        for mix, tasks in zip(parts, tests(mode), strict=True):
            assert len(tasks) == 5 and 2 <= len(mix) <= 36 and len(mix) % 2 == 0
            assert all(type(t) is int for t in mix)
            yield (
                [len(mix) // 2]
                + mix
                + [v for s, (p, q) in tasks for v in [s, 2 * p, 2 * q]]
            )
        return
    assert size >= 2
    children = []
    for bit in product(range(2), repeat=5):
        idx = tuple(2 * a + b for a, b in zip(indices, reversed(bit)))
        if all(u < v for u, v in clip(idx, size // 2)):
            children.append(idx)
    for child, sub in zip(children, parts, strict=True):
        yield from boxes(sub, negative, child, size // 2)


def run(data):
    assert (data["K"], data["H"], data["grid"]) == (128, 128, 1024)
    B = len(data["heights"])
    assert 1 <= B <= 1024 and len(data["heights"][0][0]) == 256
    cfg = dict(
        K=128,
        H=128,
        weights=[1] * B,
        heights=[[[4096 * a for a in z] for z in pair] for pair in data["heights"]],
    )
    fd, name = tempfile.mkstemp(prefix="cones-")
    os.close(fd)
    try:
        orders.build(name)
        t = orders.run(name, cfg)
        payload = feed(t)
        for neg, proof in zip((False, True), data["proof"], strict=True):
            count = 0
            for item in boxes(proof, neg):
                payload.extend(item)
                count += 1
            print("Rebuilt", count, "mixtures, signed", neg, flush=True)
        payload.append(0)
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++20",
                "-O3",
                str(ROOT / "cones.cpp"),
                "-o",
                name,
            ],
            check=True,
        )
        subprocess.run([name], input=payload.tobytes(), check=True)
        print("Second comparison passed given the four disjoint interval laws.")
    finally:
        Path(name).unlink(missing_ok=True)


if __name__ == "__main__":
    blob = (ROOT / "overlaps.json").read_bytes()
    print("overlaps.json", sha256(blob).hexdigest(), flush=True)
    run(json.loads(blob))
