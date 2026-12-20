"""First upper estimate for all mixtures with separate latitude laws."""

from itertools import pairwise
from math import factorial, isqrt

from bernstein import controls

PRICE = 10**16
UNIT = 10**21
B = 6919855408 * 10**11
DEPTH = 72
LEVELS = 17


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def errors(rows, scale):
    largest = 0
    s = 1 << 104
    for row in rows:
        a = 0
        for j, (x, y) in enumerate(row):
            check(y >= 2 * abs(x), "squares")
            q = 8 * j + 5
            a += 1 + isqrt((2 * q * y * s**2) // (scale**2 << 84)) + q * (s >> 84)
        largest = max(a, largest)
    print(
        "All weights, largest row charge ceiling in 1e-15",
        -(-largest * 10**15 // s),
        flush=True,
    )
    check(largest * 10**10 < 2 * s, "row enclosure")
    return largest, s


def divide(a):
    l = []
    r = []
    while a:
        l.append(a[0])
        r.append(a[-1])
        a = [(x + y) // 2 for x, y in pairwise(a)]
    return l, r[::-1]


def windows(y):
    bounds = []
    for j in range(LEVELS + 1):
        # n(n+1) <= 512 * 2^j
        n = (isqrt(1 + (2048 << j)) - 1) // 2
        count = min(len(y), (n + 1) // 2)
        h = 2 * count - 1
        check(h * (h + 1) <= 512 << j, "window cutoff")
        bounds.append(count)
    check(bounds[-1] == len(y), "last degree")
    return bounds


def basis(n):
    a = [1]
    for k in range(1, min(DEPTH, n) + 1):
        a.append(-(n - k + 1) * (n + k) * a[-1] // (k * k))
    return a


def check_all(y, rows, scale):
    check(y[0] == PRICE and max(map(abs, y)) <= PRICE, "prices")
    check(len(rows) == 72 and all(len(row) == len(y) for row in rows), "shape")
    errors(rows, scale)
    rest = DEPTH + 1
    check(
        4 * 256 < (rest + 1) ** 2 and 2 * UNIT * (256**rest) < factorial(rest) ** 2,
        "truncation",
    )
    check(B + 2 * (UNIT // 10**10) == 691985541 * 10**12, "upper")
    size = PRICE * scale**2
    limits = windows(y)
    polys = [basis(2 * i + 1) for i in range(len(y))]
    count = depth = 0
    margin = UNIT
    for i, row in enumerate(rows):
        weights = [q * x for q, (x, e) in zip(y, row, strict=True)]
        tail = sum(map(abs, weights))
        check(tail < size and weights[0] > 0 and 2 * (tail - weights[0]) < size, "norm")
        known = [0] * (DEPTH + 1)
        start = 0
        for j, stop in enumerate(limits):
            for index in range(start, stop):
                z = weights[index]
                tail -= abs(z)
                for r, v in enumerate(polys[index]):
                    known[r] -= z * v
            start = stop
            a = [(v * UNIT // size) >> (r * (j + 1)) for r, v in enumerate(known)]
            a[0] += B - 1 + (-tail * UNIT // size)
            d = controls(a)
            check(d[0] == a[0] and d[-1] == sum(a), "endpoints")
            if j != LEVELS:
                d = divide(d)[1]
            stack = [(d, 0)]
            while stack:
                d, l = stack.pop()
                if min(d) > 0:
                    count += 1
                    margin = min(margin, min(d))
                    depth = max(l, depth)
                else:
                    check(
                        d[0] > 0 and d[-1] > 0 and l < 30,
                        f"row {i} band {j} depth {l} sides {d[0]} {d[-1]}",
                    )
                    stack.extend((part, l + 1) for part in divide(d))
        check(tail == 0, "last tail")
        if (i + 1) % 12 == 0:
            print(
                "Polynomial rows",
                i + 1,
                "pieces",
                count,
                "depth",
                depth,
                "least in 1e-21",
                margin,
                flush=True,
            )
    return count, depth, margin
