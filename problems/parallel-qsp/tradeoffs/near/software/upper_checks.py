"""Feasibility and certified continuous costs for selected upper constructions.

For complex locations the degree-five cleared log derivative is isolated
in a Bernstein basis. Its signs and dyadic bounds use integers.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import pairwise
from math import ceil, comb, gcd, lcm
from random import Random

import near_cert as c
from near_cert import I, box, check


def binary(x):
    return box(x.numerator) / x.denominator


def approx(x):
    return Q(x.a + x.b, 2 * c.S)


def logarithm(x):
    return approx(binary(Q(x)).log())


def times(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            out[j + k] += x * y
    return out


def stationary(sites, counts, depth=210):
    # x=2t-1. Use homogeneous coefficients in t,1-t.
    data = []
    for (a, b), m in zip(sites, counts):
        if not m:
            continue
        d = lcm(a.denominator, b.denominator)
        x, y = int(a * d), int(b * d)
        factor = ((d + x) ** 2 + y * y, 2 * (x * x + y * y - d * d), (d - x) ** 2 + y * y)
        derivative = (-(d + x) * d * m, (d - x) * d * m)
        data.append((factor, derivative))
    n = 2 * len(data) - 1
    coeff = [0] * (n + 1)
    for i, (_, derivative) in enumerate(data):
        p = derivative
        for j, (factor, _) in enumerate(data):
            if i != j:
                p = times(p, factor)
        coeff = [x + y for x, y in zip(coeff, p)]
    divisors = [comb(n, i) for i in range(n + 1)]
    scale = lcm(*divisors)
    initial = [(x * (scale // d)) << (n * depth) for x, d in zip(coeff, divisors)]
    todo = [(Q(-1), Q(1), initial, depth)]
    yield Q(-1), Q(-1)
    yield Q(1), Q(1)
    while todo:
        x, y, row, budget = todo.pop()
        if min(row) >= 0 or max(row) <= 0:
            continue
        if not budget:
            yield x, y
            continue
        left, right = [row[0]], [row[-1]]
        while len(row) > 1:
            row = [(u + v) // 2 for u, v in pairwise(row)]
            left.append(row[0])
            right.append(row[-1])
        z = (x + y) / 2
        if not row[0]:
            yield z, z
        todo.extend(((x, z, left, budget - 1), (z, y, right[::-1], budget - 1)))


def norm(sites, counts):
    lows = []
    highs = []
    for x, y in stationary(sites, counts):
        lower = upper = box(0)
        for (a, b), m in zip(sites, counts):
            if not m:
                continue
            lo = max(a - y, x - a, 0) ** 2 + b * b
            hi = max((x - a) ** 2, (y - a) ** 2) + b * b
            if not hi:
                upper = lower = None
                break
            h = binary(hi)
            check(h.a > 0, "raise dyadic precision")
            upper += m * h.log() / 2
            l = binary(lo)
            if not l.a:
                lower = None
            if lower is not None:
                lower += m * l.log() / 2
        if upper is not None:
            highs.append(upper.b)
        if lower is not None:
            lows.append(lower.a)
    out = I(max(lows), max(highs))
    check((out.b - out.a) << 90 < c.S, "norm accuracy")
    return out


def collision(den, p, masses, widths, charge=None):
    seen = {}
    for i in range(den // (2 * p) + 1):
        share = Q(i * p, den)
        represented = [divmod(m * share, 1) for m in masses]
        frac = [x[1] for x in represented]
        counts = [x[0] for x in represented]
        cell = tuple(t // h for t, h in zip(frac, widths))
        if charge:
            val = sum(t * w for t, w in zip(frac, charge))
            cell += (val // widths[0],)
        if cell in seen:
            x, origin = seen[cell]
            return share - x, [u - v for u, v in zip(counts, origin)]
        seen[cell] = (share, counts)
    raise ArithmeticError("missing collision")


def distance(x, y):
    return max(abs(x), abs(y), abs(x + y))


def allocate(n, r, m, l, S, kind):
    N = n - m - l
    M = m + l
    L = logarithm(n)
    delta = Q(r, n)
    d = L * delta
    A, B = logarithm(S / m), logarithm(Q(m, l))
    if kind in ("regular", "full"):
        t = 5 * approx(binary(d).sqrt())
        charge = (logarithm(2 * S / m), -logarithm(2 * S / l)) if kind == "regular" else (0, L)
        beta, (i, j) = collision(N, ceil(delta * N), (m, l), (t, t), charge)
        return beta, [int(N * beta), i, j], kind
    if kind == "rectangle":
        ratio = (1 + B) / (1 + A)
        widths = [6 * approx(binary(delta * v).sqrt()) for v in (ratio, 1 / ratio)]
        beta, (i, j) = collision(N, ceil(delta * N), (M, l), widths)
        return beta, [int(N * beta), i - j, j], kind
    if delta * M >= Q(1, 4):
        t = 10 * approx(binary(d).sqrt())
        beta, (u, j) = collision(M, ceil(delta * M), (N, l), (t, t / L))
        check((M * beta).denominator == 1, "aggregate")
        return beta, [u, int(M * beta) - j, j], "aggregate"
    bound = 4 * A * B / (3 * N)
    check(A > 0 and B > 0, "hexagon prices")
    for s in range(1, min(200000, N // 2) + 1):
        i = round(Q(M * s, N))
        j = round(Q(l * s, N))
        x, y = A * (Q(M * s, N) - i), B * (Q(l * s, N) - j)
        if distance(x, y) ** 2 <= bound:
            break
    else:
        raise ArithmeticError("finite search cutoff")
    tag = "hexagon"
    if s < r:
        check(i == j == 0, "forbidden index")
        # The sign distinguishes M <= M0 from M > M0.
        if delta * M * M * (L - logarithm(M)) <= logarithm(M):
            s = r
            tag = "direct"
        else:
            g = gcd(M, l)
            if g > 1:
                i = M // g
            else:
                i = pow(l, -1, M)
                i = min(i, M - i)
            j = round(Q(l * i, M))
            y = B * (Q(l * i, M) - j)
            s = round(Q(N, M) * (i - y / (2 * A)))
            tag = "shifted"
    return Q(s, N), [s, i - j, j], tag


def trial(job, imag):
    kind, n, r, m, l = job
    N = n - m - l
    S = 1 + Q(n, 1) / (1 + imag * imag)
    near = Q(1, n**2) if imag else Q(0)
    if kind == "regular":
        pts = [(0, imag), (1, near), (-1, near)]
    elif kind == "full":
        pts = [(0, imag), (Q(3, 5), near), (-1, near)]
    elif kind == "rectangle":
        pts = [(0, imag), (1 - m / S, near), (1 - m / S + Q(1, n**3), 2 * near)]
    else:
        pts = [(0, imag), (1 - Q(7, 25) * m / S, near), (1, 2 * near)]
    sites = [(Q(x), Q(y)) for x, y in pts]
    check(N >= m >= l >= 1, "input counts")
    t, u, label = allocate(n, r, m, l, S, kind)
    counts = [N, m, l]
    v = [a - b for a, b in zip(counts, u)]
    check(min(u + v) >= 0 and max(sum(u), sum(v)) <= n - r, ("inventory", job, u))
    check(Q(r, n) <= t <= Q(n - r, n), ("share", job, t))
    check(max(abs(t * m - i) for m, i in zip(counts, u)) < 1, ("large error", job, u))
    z = norm(sites, u) + norm(sites, v) - norm(sites, counts)
    check(z.b >= 0 and (z.b - z.a) << 85 < c.S, "normalization")
    return label


def plane():
    rng = Random(128)
    jobs = 0
    for _ in range(1800):
        N = rng.randrange(20, 550)
        M = rng.randrange(2, N)
        l = rng.randrange(1, M // 2 + 1)
        A, B = rng.randrange(1, 31), rng.randrange(1, 31)
        if 4 * A * B >= 3 * N * min(A, B) ** 2:
            continue
        best = None
        for s in range(1, N // 2 + 1):
            x = A * (M * s % N)
            y = B * (l * s % N)
            h = min(distance(u, v) for u in (x, x - A * N) for v in (y, y - B * N))
            if best is None or h < best:
                best = h
        check(3 * best * best <= 4 * A * B * N, "hexagon")
        jobs += 1
    print(jobs, "weighted lattices verified with integer arithmetic")


def main():
    c.BITS = 510
    c.S = 1 << c.BITS
    c.L = I(*c.series(1, 3))
    plane()
    jobs = [
        ("regular", 10**9, 1500, 151, 19),
        ("full", 10**9, 1000, 300000000, 7),
        ("rectangle", 10**9, 1500, 3600, 3600),
        ("cluster", 10**9, 50000, 100000, 23),
        ("cluster", 10**10, 100000, 24999, 1),
        ("cluster", 10**6, 1, 1731, 1),
        ("cluster", 10**6, 2, 425, 1),
        ("cluster", 10**6, 2, 920, 1),
        ("cluster", 10**6, 3, 539, 1),
        ("cluster", 10**9, 1000, 501, 3),
    ]
    stats = Counter()
    for job in jobs:
        for imag in (Q(0), Q(1, 8)):
            stats[trial(job, imag)] += 1
    stats[trial(jobs[1], Q(10**24))] += 1
    check(
        set(stats)
        == {"regular", "full", "rectangle", "aggregate", "hexagon", "shifted", "direct"},
        "branch coverage",
    )
    print(dict(stats))
    print("All allocations feasible, all continuous log costs enclosed to width < 2^-85.")


if __name__ == "__main__":
    main()
