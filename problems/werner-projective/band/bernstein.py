"""A lower polynomial in a rescaled distance to the pole."""

from fractions import Fraction as F
from itertools import pairwise
from math import comb, lcm

D = 10**21
DEG = 800
CAP = 691985275020 * 10**9


def require(ok, why):
    if not ok:
        raise ValueError(why)


def power_bound(c, high):
    # CAP/D minus the dual polynomial evaluated at t=1-u/4096.
    pairs = [(1, -c[0])] + [(2 * i + 1, abs(z)) for i, z in enumerate(c) if i] + high
    require(sum(abs(a) for n, a in pairs) < D, "coefficient norm")
    require(all(0 < n <= 24600 and n % 2 == 1 for n, a in pairs), "degree")
    require(
        4096 * (c[0] - CAP + sum(abs(a) for n, a in pairs[1:])) < c[0],
        "complement of polar interval",
    )
    # Successive summands of the omitted series decrease by a factor <1/4.
    m = DEG + 1
    n = 24600
    require(4 * n * (n + 1) < 8192 * (m + 1) ** 2, "geometric tail")
    require(2 * D * comb(n, m) * comb(n + m, m) < 8192**m, "truncation")
    sums = [0] * (DEG + 1)
    sums[0] = CAP - 1
    for n, a in pairs:
        v = a
        sums[0] += v
        for j in range(1, min(DEG, n) + 1):
            v = -(n - j + 1) * (n + j) * v // (j * j)
            sums[j] += v
    return [v >> (13 * j) for j, v in enumerate(sums)]


def controls(coeff):
    # Binomial transform from powers u^j to degree-DEG Bernstein coefficients.
    n = len(coeff) - 1
    row = [comb(n, j) for j in range(n + 1)]
    r = lcm(*row)
    a = [x * (r // b) for x, b in zip(coeff, row)]
    v = []
    while a:
        v.append(a[0] // r)
        a = [x + y for x, y in pairwise(a)]
    return v


def check(c, high):
    coeff = power_bound(c, high)
    a = controls(coeff)
    require(a[0] == coeff[0] and a[-1] == sum(coeff), "endpoint conversion")
    stack = [(a, 0)]
    leaves = depth = 0
    minimum = D
    while stack:
        a, d = stack.pop()
        l = min(a)
        if l > 0:
            leaves += 1
            depth = max(d, depth)
            minimum = min(minimum, l)
            continue
        require(
            a[0] > 0 and a[-1] > 0 and d < 48,
            f"dual polynomial, depth {d}, ends {a[0]} and {a[-1]}",
        )
        left = []
        right = []
        while a:
            left.append(a[0])
            right.append(a[-1])
            a = [(x + y) // 2 for x, y in pairwise(a)]
        require(left[-1] == right[-1], "shared boundary")
        stack.extend([(right[::-1], d + 1), (left, d + 1)])
    print(
        "Dual Bernstein leaves",
        leaves,
        "depth",
        depth,
        "positive margin in 1e-21",
        minimum,
    )
    return F(CAP, D)
