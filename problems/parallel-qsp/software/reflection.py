#!/usr/bin/env python3
"""Optimize a symmetric two-thread filter near a strict peak at zero."""

from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb, isqrt, lcm, prod
from pathlib import Path

from algebra import aberth
from solve import save
from verify import coefficients, read, require

from reflection_check import check, display


def encoded(a):
    """Packed (sum, zero parity, base-three word) using an even stride."""
    step = 1 << (3 ** len(a)).bit_length()
    # code 0 -> -1, 1 -> zero, 2 -> +1. The low bit is zero parity.
    rows = [0]
    for i, v in enumerate(a):
        b = v * step * 2
        term = 3**i * 2
        rows = (
            [s - b for s in rows]
            + [(s ^ 1) + term for s in rows]
            + [s + b + 2 * term for s in rows]
        )
    return step * 2, rows


def decode(u, n):
    d = []
    for _ in range(n):
        u, v = divmod(u, 3)
        d.append(v - 1)
    return d


def halves(a):
    k = len(a) // 2
    size, tab = encoded(a[:k])
    b = [[], []]
    for val in tab:
        b[val & 1].append(val)
    for part in b:
        part.sort()
    return k, size, b


def stream(a):
    # Enumerate the other half without materializing its sorted table.
    k = len(a) // 2
    base = 3**k
    stride, rows = encoded(a[:k])
    step, outer = encoded(a[k:])
    for val in outer:
        t, m = divmod(val, step)
        b = m // 2 * base
        s = m & 1
        for v in rows:
            yield t + v // stride, s ^ (v & 1), b + (v % stride) // 2


def closest(a):
    k, size, parts = halves(a)
    best = None
    for t, parity, word in stream(a[k:]):
        if word > (3 ** (len(a) - k)) // 2:
            continue
        b = parts[parity]
        j = bisect_left(b, -t * size)
        for i in (j, j - 1):
            if 0 <= i < len(b):
                v = b[i]
                q = (abs(t + v // size), word, (v % size) // 2)
                if best is None or q < best:
                    best = q
    if best is None:
        raise ValueError("no balanced word")
    t, b, c = best
    d = decode(c, k) + decode(b, len(a) - k)
    return t, [-x for x in d] if d[::-1] > [0] * len(d) else d


def near(a, radius):
    """One representative of each reflected pair of ternary words."""
    k, size, parts = halves(a)
    for t, parity, word in stream(a[k:]):
        if word > (3 ** (len(a) - k)) // 2:
            continue
        b = parts[parity]
        j = bisect_left(b, (-t - radius) * size)
        h = (-t + radius + 1) * size
        while j < len(b) and b[j] < h:
            d = decode((b[j] % size) // 2, k) + decode(word, len(a) - k)
            if d[::-1] <= [0] * len(a):
                yield d
            j += 1


def options(d):
    """Fix the first paired allocation up to reflection and bin exchange."""
    free = [i for i, t in enumerate(d) if not t]
    if len(free) % 2:
        raise ValueError("odd number of paired choices")
    for both in combinations(free, len(free) // 2):
        if both and both[0] != free[0]:
            break
        yield [t if t else 2 if i in both else -2 for i, t in enumerate(d)]


def centers(poly, bits):
    D = lcm(*(v.denominator for v in poly))
    q = [int(D * t) for t in poly[::2]]
    for phase in (0.31, 0.19, 0.43):
        rows = []
        for x, y in aberth(q, 2 * bits, phase):
            if y > 0:
                d = isqrt(x * x + y * y)
                rows.append([isqrt((d + x) // 2), isqrt((d - x) // 2)])
        if len(rows) * 4 + 1 == len(poly):
            return sorted(rows)
    raise ArithmeticError("could not find symmetric upper representatives")


def bins(z, pick):
    a, b = [], []
    for (x, y), d in zip(z, pick):
        for h in (1, -1):
            (a if d == 2 or h == d else b).append((h * x, y))
    return a, b


def peak(row, B):
    t = 0
    for _ in range(16):
        g = h = 0
        for x, y in row:
            a = t - x
            d = a * a + y * y
            g += 2 * a * B * B // d
            h += 2 * (y * y - a * a) * B**3 // (d * d)
        if h >= 0:
            raise ArithmeticError("need a strict central maximum")
        delta = g * B // h
        if abs(delta) <= 2:
            break
        t -= delta
        if abs(t) > B:
            raise ArithmeticError("central search left the interval")
    return t


def candidate(z, B, pick, S):
    rows = bins(z, pick)
    pts = [peak(row, B) for row in rows]
    tops = []
    for row, t in zip(rows, pts):
        g = prod((t - x) ** 2 + y * y for x, y in row)
        q = prod(x * x + y * y for x, y in row)
        tops.append(16 + (S * g) // q)
    return pts, tops


def slope(z, B, S):
    return [(4 * x * B * S) // (x * x + y * y) for x, y in z]


def balance(z, B, d):
    """For a tentative slope, balance the two rounded curvatures at zero."""
    b = [(2 * B**3 * (y * y - x * x)) // (x * x + y * y) ** 2 for x, y in z]
    return min(
        (abs(sum(v * (t // 2) for v, t in zip(b, a) if abs(t) == 2)), a)
        for a in options(d)
    )[1]


def bandwidth(poly, z, B, S, t, top):
    """A deliberately outward estimate. The checker uses direct endpoints."""
    at = Q(t, B)
    v = Q(0)
    for a in reversed(poly[::2]):
        v = v * at**2 + a
    tol = ceil((Q(prod(top), S * S) * poly[0] / v - 1) * S / at)
    for x, y in z:
        d = x * x + y * y
        q = (x - 8) ** 2 + (y - 8) ** 2 + t * t
        delta = 16 * (x + y) + 128 + t * t
        g = Q(4 * x * B, d)
        r = Q(2 * t * (x + 8), q)
        require(0 <= r < 1, "unusable reflected sample")
        err = (32 * B + g * delta) / q + Q(4 * (x + 8) * B, q) * r**2 / (1 - r**2)
        tol += 4 + ceil(S * err)
    return tol


def set_best(doc, word, B, S):
    pts, top = candidate(doc["centers"], B, word, S)
    doc.update(best=word, upper=top, points=pts, stage="candidate")


def start(poly, bits=200, precision=132, limit=100000):
    p = coefficients(poly)
    require(
        len(p) >= 5 and len(p) % 4 == 1 and not any(p[1::2]) and p[0] > 0 and p[-1] > 0,
        "expected a positive even polynomial of degree 4m",
    )
    require(bits >= precision + 32 and precision >= 16, "insufficient precision")
    z = centers(p, bits)
    B, S = 1 << bits, 1 << precision
    _, d = closest(slope(z, B, S))
    v = d.count(0)
    require(comb(v, v // 2) <= 2 * limit, "too many completions of the first pattern")
    pick = balance(z, B, d)
    doc = dict(
        format="pqsp-reflection-1",
        polynomial=list(map(str, p)),
        centers=z,
        bits=bits,
        precision=precision,
    )
    set_best(doc, pick, B, S)
    return doc


def finish(doc, limit=100000):
    p = coefficients(doc["polynomial"])
    z = doc["centers"]
    B, S = 1 << doc["bits"], 1 << doc["precision"]
    a = slope(z, B, S)
    t = max(
        1, B >> (doc["precision"] // 2), abs(doc["points"][0] - doc["points"][1]) // 2
    )
    w = bandwidth(p, z, B, S, t, doc["upper"])
    require(w >= 0, "bad cutoff")
    groups = []
    for d in near(a, w):
        for word in options(d):
            require(len(groups) < limit, "too many survivors")
            groups.append(word)
    require(doc["best"] in groups, "starting word outside reflected band")
    all_points = []
    for word in groups:
        pts, top = candidate(z, B, word, S)
        all_points.append((word, pts))
        if prod(top) < prod(doc["upper"]):
            doc.update(points=pts, upper=top, best=word)
    cuts = [[word, *pts] for word, pts in all_points if word != doc["best"]]
    doc.update(stage="winner", t=t, width=w, cuts=cuts)
    return doc


def run(poly, path, resume=False, pause=False, bits=200, precision=132, limit=100000):
    path = Path(path)
    require(limit > 0, "positive survivor limit required")
    if resume:
        doc = read(path)
        report = check(doc, poly, limit, require_complete=False)
        if doc["stage"] == "winner":
            return report
    else:
        require(not path.exists(), "choose a new path or resume")
        doc = start(poly, bits, precision, limit)
        report = check(doc, poly, limit, require_complete=False)
        save(doc, path)
    if pause:
        return report
    finish(doc, limit)
    report = check(doc, poly, limit)
    save(doc, path)
    return report


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("proof", type=Path)
    p.add_argument("--exact", action="store_true")
    p.add_argument("--resume", action="store_true")
    p.add_argument(
        "--pause", action="store_true", help="stop after a checked feasible allocation"
    )
    p.add_argument(
        "--large",
        action="store_true",
        help="allow more than 27 pairs (exponential search)",
    )
    p.add_argument("--bits", type=int, default=200)
    p.add_argument("--precision", type=int, default=132)
    p.add_argument("--limit", type=int, default=100000)
    a = p.parse_args()
    require(
        a.input.resolve() != a.proof.resolve(),
        "distinct input and proof paths required",
    )
    poly = read(a.input)
    if len(poly) > 109 and not a.large:
        p.error("use --large above degree 108")
    report = run(poly, a.proof, a.resume, a.pause, a.bits, a.precision, a.limit)
    print(
        "winner proved" if report["checked"] else "candidate only",
        report["patterns"],
        "patterns,",
        report["checked"],
        "representatives,",
        "K^2 - 1 between",
        display(report["bounds"], a.exact),
    )


if __name__ == "__main__":
    main()
