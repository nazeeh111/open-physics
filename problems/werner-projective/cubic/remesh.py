"""Second exact meridian test. Uses extrema and a redistribution of pair costs."""

from itertools import pairwise
from math import isqrt

ONE = 10**9
H = 160
N = 48
D = H * (2 * N)
SLACK = (ONE + 1023) // 1024


def ceiling(x, y):
    return -((-x) // y)


def cosine(z):
    return isqrt(ONE**2 * (D**2 - z * z)) // D


def extrema(i, j, a, b, denom):
    """Range of (a*x**3+b*x)/denom on [i,j]/ONE in fixed point."""

    def val(x):
        return a * x * x * x + b * ONE**2 * x

    vals = [val(i), val(j)]
    # At most one internal extremum on a nonnegative interval.
    if a * b < 0 and 3 * abs(a) * i * i <= abs(b) * ONE**2 <= 3 * abs(a) * j * j:
        root = isqrt(abs(b) * ONE**2 // (3 * abs(a)))
        # At the true critical point r the numerator is 2*b*r/3.
        vals += [2 * b * ONE**2 * root // 3, ceiling(2 * b * ONE**2 * (root + 1), 3)]
        vals += [ceiling(2 * b * ONE**2 * root, 3), 2 * b * ONE**2 * (root + 1) // 3]
    div = denom * ONE**2
    return min(vals) // div, ceiling(max(vals), div)


def cells(index):
    left = index * (2 * N)
    right = left + 2 * N
    cos_min = cosine(right)
    # v=(h/2+4h^3/5)/cos(h)^3 with cos(h) here meaning sqrt(1-h^2).
    v = (
        ONE**4
        * left
        * (5 * D * D + 8 * left * left)
        // (10 * D**3 * (cosine(left) + 1) ** 3)
    )
    points = [0, H] + [2 * k * H for k in range(1, N + 1)]
    for kind in (-1, 1, 0):
        for a, b in pairwise(points):
            if kind == 0:
                z, t = a, b
            elif kind < 0:
                z, t = max(left - b, 0), right - a
            else:
                z, t = left + a, min(right + b, D)
            if z >= t:
                continue
            cap = min(b - a, t - z)
            low = cosine(t)
            if kind:
                base = ONE // 2 + 4 * ONE * (z * z + z * left + left * left) // (
                    5 * D * D
                )
                # 4(x^2+xy+y^2) >= 3(x+y)^2.
                slope = base + 3 * v * (z + left) * (low + cos_min) // (4 * D * ONE)
                m = slope * a
            else:
                slope = ONE // 2 + 4 * z * z * ONE // (5 * D * D)
                m = slope * a + v * D * low**3 // ONE**3
            l, r = z * ONE // D, ceiling(t * ONE, D)
            aa = extrema(l, r, -1, 1, 1)
            bb = extrema(l, r, 8, -3, 5)
            cc = extrema(low, cosine(z) + 1, 100, -89, 20)
            if kind != 1:
                cc = -cc[1], -cc[0]
            core = not a and (kind != 0 or not index)
            yield cap, m, slope, core, aa, bb, cc


def span(x, y):
    a, b = x
    c, d = y
    vals = a * c, a * d, b * c, b * d
    return min(vals), max(vals)


def coefficient(one, two):
    # After summing the two positive parts the answer is even in the
    # even kernel. Take the larger absolute endpoint of its interval.
    a, b = span(one[4], two[4])
    c, d = span(one[5], two[5])
    _, u = span(one[6], two[6])
    e = max(abs(13125 * a + 12100 * c), abs(13125 * b + 12100 * d))
    o = 1442 * u
    return ceiling(max(0, o + e, 2 * o), 4000 * ONE) + SLACK


def balance(budget, cost):
    """Assign each pair's entire profit to its endpoints within their budgets."""
    n = len(budget)
    allocated = [row.copy() for row in cost]
    room = [b - sum(row) for b, row in zip(budget, allocated)]
    if min(budget) < 0:
        raise ArithmeticError("negative budget")
    # Maintain the amount of each pair charged to either vertex. To
    # relieve an overload, increase its height until it can transfer
    # some of its charge to a lower neighbor. A vertex with spare
    # capacity always stays at height zero until loaded.
    height = [0] * n
    active = [i for i in range(n) if room[i] < 0]
    steps = 0
    while active:
        i = active.pop()
        row = allocated[i]
        while room[i] < 0:
            lower = n + 1
            for j, amount in enumerate(row):
                if not amount:
                    continue
                if height[j] >= height[i]:
                    lower = min(lower, height[j])
                    continue
                moved = min(-room[i], amount)
                steps += 1
                if 0 <= room[j] < moved:
                    active.append(j)
                room[i] += moved
                room[j] -= moved
                row[j] -= moved
                allocated[j][i] += moved
                if not room[i]:
                    break
            if room[i] < 0:
                if lower >= n:
                    raise ArithmeticError(("overloaded", i))
                height[i] = lower + 1
    # Only this direct check is needed from the allocation algorithm.
    for i, row in enumerate(allocated):
        if min(row) < 0 or sum(row) > budget[i]:
            raise ArithmeticError("bad vertex")
        for j in range(i):
            if row[j] + allocated[j][i] != 2 * cost[i][j]:
                raise ArithmeticError("bad pair")
    return steps


def case(index):
    records = list(cells(index))
    n = len(records)
    cost = [[0] * n for _ in records]
    budget = []
    for i, one in enumerate(records):
        w, m, s, core = one[:4]
        if core:
            if sum(coefficient(one, r) for r in records if r[3]) > s:
                raise ArithmeticError("core row")
            budget.append(2 * w * m)
        else:
            budget.append(2 * w * m - max(0, coefficient(one, one) - s) * w * w)
        for j in range(i):
            two = records[j]
            if not (core and two[3]):
                cost[i][j] = cost[j][i] = coefficient(one, two) * w * two[0]
    return n, balance(budget, cost)


def angular(n):
    a = []

    def C(k):
        return isqrt(ONE**2 * (n * n - k * k)) // n

    for j in range(n):
        t = j * ONE // n
        T = ceiling((j + 1) * ONE, n)
        L = extrema(t, T, -1, 1, 1)
        M = extrema(t, T, 3, -1, 2)  # z-1.5z(1-z²)
        u = C(j + 1)
        v = C(j) + 1
        O = extrema(u, v, 125, -116, 25)
        P = extrema(u, v, 1, 0, 1)
        s = 46 * ONE // 125 + (7 * j * j * ONE) // (5 * n * n)
        a.append((L, M, O, P, s))
        # The odd feature is 5c³-4.64c.
    return a


def coeff(i, j):
    a, b = span(i[0], j[0])
    c, d = span(i[1], j[1])
    l, r = span(i[2], j[2])
    x, y = span(i[3], j[3])
    e = max(8400 * b + 9040 * d, -8400 * a - 9040 * c)
    o = max(1021 * r + 200 * y, -1021 * l - 200 * x)
    return ceiling(max(e, o), 1000 * ONE) + SLACK


def moments(n=80):
    X = angular(n)
    J = [[0] * n for _ in range(n)]
    B = []
    for i, x in enumerate(X):
        k = coeff(x, x)
        B.append(2 * x[4] * i - max(0, k - x[4]))
        for j in range(i):
            J[i][j] = J[j][i] = coeff(x, X[j])
    count = balance(B, J)
    print(
        f"Third angular moments II passed on {n} cells with {count} reallocations.",
        flush=True,
    )


def main():
    moments()
    size = 0
    steps = 0
    for i in range(3 * H // 5):
        try:
            n, k = case(i)
        except ArithmeticError as exc:
            raise ArithmeticError(("height interval", i)) from exc
        size += n
        steps += k
    print(
        f"Meridians II passed on {3 * H // 5} height intervals and {size} vertical cells. Checked {steps} reallocations."
    )


if __name__ == "__main__":
    main()
