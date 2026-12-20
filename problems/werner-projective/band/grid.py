"""Second check of separate latitude laws. Direct interpolation on dyadic intervals."""

from itertools import pairwise
from math import comb, factorial, isqrt, lcm

UNIT = 1 << 194
D = 10**16
TOP = 6919855408
COUNT = 36
WIDTH = COUNT - 1


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def stencil():
    d = WIDTH
    norm = [comb(d, j) for j in range(d + 1)]
    r = lcm(*norm)
    A = [[0] * (d + 1) for _ in norm]
    for k in range(d + 1):
        c = [(-1) ** (d - k) * norm[k]]
        for j in range(d + 1):
            if j != k:
                c = [(d - j) * u - j * v for u, v in zip([0] + c, c + [0], strict=True)]
        for v, w in enumerate(c):
            A[v][k] = w * (r // norm[v])
    scale = r * factorial(d)
    M = 0
    for i, row in enumerate(A):
        for p in range(d + 1):
            z = sum(x * j**p for j, x in enumerate(row))
            need(z * comb(d, p) == scale * d**p * comb(i, p), "stencil")
        M = max(M, sum(map(abs, row)))
    return A, scale, M


def points(dyad, last, n):
    for i in range(COUNT):
        # 1-t in [2^(-j-1),2^(-j)] or [0,2^(-j)] on the final band
        if dyad != last:
            m = WIDTH << (dyad + 1)
            t = m - WIDTH - i
        else:
            m = WIDTH << dyad
            t = m - i
        a = UNIT
        b = UNIT * t // m
        z = [b]
        for k in range(2, n + 1):
            a, b = b, ((2 * k - 1) * t * b - (k - 1) * m * a) // (k * m)
            if k % 2:
                z.append(b)
        yield z


def prices(weights, data, scale):
    bands = []
    largest = 0
    X = 1 << 120
    for pair in data:
        row = []
        diff = 0
        for j, (a, b) in enumerate(pair):
            need(b >= 2 * abs(a), "projection")
            error = isqrt(((8 * j + 5) * X * X) >> 84) + 1
            amplitude = isqrt((b * X * X) // (2 * scale * scale)) + 1
            diff += error * (2 * amplitude + error)
            row.append(a * weights[j])
        need(row[0] > 0 and sum(map(abs, row)) < scale * scale * D, "coefficient norm")
        need(2 * sum(map(abs, row[1:])) < scale * scale * D, "negative side")
        bands.append(row)
        largest = max(diff, largest)
    print(
        "Row errors, largest ceiling in 1e-15",
        -(-largest * 10**15 // (X * X)),
        flush=True,
    )
    need(largest * 10**10 < 2 * X * X, "row allowance")
    return bands


def positive(L):
    todo = [L]
    count = 0
    least = 1 << 1000
    while todo:
        p = todo.pop()
        m = min(p)
        if m > 0:
            count += 1
            least = min(least, m)
            continue
        need(p[0] > 0 and p[-1] > 0 and count + len(todo) < 4096, "interpolation sign")
        a = [p[0]]
        b = [p[-1]]
        for i in range(1, len(p)):
            p = [(x + y) >> 1 for x, y in pairwise(p)]
            a.append(p[0])
            b.append(p[-1])
        todo.extend((a, b[::-1]))
    return count, least


def check_all(y, rows, scale):
    need(len(y) == 2048 and y[0] == D and max(map(abs, y)) == D, "prices")
    need(len(rows) == 72 and all(len(r) == 2048 for r in rows), "dimensions")
    need(TOP + 2 == 6919855410, "constant")
    vals = prices(y, rows, scale)
    mass = scale**2 * D
    M, m, u = stencil()
    h = COUNT
    need(
        10**21 * 128**h * factorial(h - 1) < factorial(h) ** 2 * (h - 1) ** h,
        "Lagrange error",
    )
    need(u * 4095 * 4096 * 10**21 < 2 * m * UNIT, "matrix error")
    print("Stencil checked. Absolute row sum ceiling", -(-u // m), flush=True)
    count = 0
    least = 1 << 900
    div = m * UNIT * mass
    for j in range(18):
        n = 1
        while n + 2 < 4096 and (n + 2) * (n + 3) <= 512 * (2**j):
            n += 2
        need(n * (n + 1) <= (256 if j == 17 else 512) * (2**j), "interval width")
        need(j != 17 or n == 4095, "polar closure")
        k = (n + 1) // 2
        table = list(points(j, 17, n))
        # Columns evaluated exactly as integer dot products at all interpolation nodes.
        for row in vals:
            tail = sum(map(abs, row[k:]))
            low = row[:k]
            sample = [sum(a * b for a, b in zip(low, z, strict=True)) for z in table]
            budget = (TOP * mass - 10**10 * tail) * m * UNIT
            # Strictly more than both error allowances, in units of 10^-21.
            p = [
                (budget - 10**10 * sum(c * a for c, a in zip(r, sample, strict=True)))
                * 10**11
                - 2 * div
                for r in M
            ]
            c, l = positive(p)
            count += c
            least = min(l, least)
        print(
            "Check band",
            j,
            "degree",
            n,
            "count",
            count,
            "least per 1e-21",
            least // div,
            flush=True,
        )
    return count, least // div
