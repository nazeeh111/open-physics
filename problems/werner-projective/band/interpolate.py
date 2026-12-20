"""Independent ceiling by Legendre recurrence and local interpolation."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import pairwise
from math import comb, factorial, lcm

S = 10**21
CAP = 691985275020 * 10**9
PRICE = 10**9
ORDER = 15
STENCIL = tuple(range(-7, 9))
END = 91 * 16


def check_true(value, text):
    if not value:
        raise ArithmeticError(text)


def matrix():
    # Lagrange polynomials at mesh indices -7 through 8.
    columns = []
    for j in STENCIL:
        p = [Q(1)]
        for k in STENCIL:
            if j == k:
                continue
            p = [(x - k * y) / (j - k) for x, y in zip([0] + p, p + [0], strict=True)]
        col = []
        for i in range(ORDER + 1):
            col.append(sum(c * comb(i, r) / comb(ORDER, r) for r, c in enumerate(p)))
        check_true(col[0] == int(j == 0) and col[-1] == int(j == 1), "endpoints")
        columns.append(col)
    scale = lcm(*(v.denominator for col in columns for v in col))
    mat = [[int(x * scale) for x in row] for row in zip(*columns, strict=True)]
    for row in mat:
        check_true(
            sum(row) == scale and sum(map(abs, row)) < 4 * scale, "interpolation norm"
        )
    return scale, mat


def check(c, high):
    weights = {1: -c[0]}
    weights.update({2 * i + 1: abs(x) for i, x in enumerate(c) if i})
    for n, v in high:
        check_true(
            type(n) is int and 4095 < n < 24600 and n % 2 == 1 and n not in weights,
            "frequency",
        )
        weights[n] = v
    excess = sum(map(abs, weights.values())) - c[0]
    check_true(excess * 10**4 < 2 * S and c[0] + excess < S, "absolute weights")
    check_true(
        (2 * 4096**2 - END**2 // 256) * c[0] < (CAP - excess) * 2 * 4096**2,
        "remaining interval",
    )
    check_true(3 + Q(2, 10000) * 3**13 < 330, "analytic disk bound")
    check_true(330 * factorial(8) ** 2 * S < PRICE * 32**16, "remainder")
    D = 1 << 96
    hi = max(weights)
    a = [weights.get(n, 0) for n in range(hi + 1)]
    delta = hi * (hi + 1) // 2

    @lru_cache(None)
    def node(j):
        # x=j/16 and t=1-x^2/(2*4096^2) exactly.
        t = (1 << 33) - j * j
        y = D
        z = (D * t) >> 33
        v = a[1] * z
        for n in range(2, hi + 1):
            y, z = z, (((2 * n - 1) * t * z) - (((n - 1) * y) << 33)) // (n << 33)
            if n % 2:
                v += a[n] * z
        return CAP * D + v

    r, mat = matrix()
    correction = r * (4 * delta * S + PRICE * D)
    cells = 0
    low = S * D * r
    for j in range(END):
        ys = [node(abs(j + k)) for k in STENCIL]
        poly = [
            sum(x * y for x, y in zip(row, ys, strict=True)) - correction for row in mat
        ]
        stack = [(poly, 0)]
        while stack:
            p, d = stack.pop()
            if min(p) > 0:
                low = min(low, min(p))
                cells += 1
                continue
            check_true(
                p[0] > 0 and p[-1] > 0 and d < 32, f"bad interpolation at {j} level {d}"
            )
            l = []
            u = []
            while p:
                l.append(p[0])
                u.append(p[-1])
                p = [(x + y) >> 1 for x, y in pairwise(p)]
            stack.append((l, d + 1))
            stack.append((u[::-1], d + 1))
        if j % 256 == 255:
            print("Interpolation through", j, flush=True)
    print("Dual interpolation leaves", cells, "margin in 1e-21", low // (D * r))
    return Q(CAP, S)
