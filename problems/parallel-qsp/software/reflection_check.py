#!/usr/bin/env python3
"""Check a reflected-pair optimum. No floating point, proposals or root solver."""

from argparse import ArgumentParser
from decimal import ROUND_CEILING, ROUND_FLOOR, Context, Decimal
from fractions import Fraction as Q
from heapq import heapify, heappop, heappush
from itertools import combinations, product
from math import comb, lcm, prod

from verify import coefficients, convolution, exact_text, integer, read, require


def ceiling(x):
    return -(-x.numerator // x.denominator)


def polynomial_value(p, t, B):
    """Numerator of B**degree times an integer polynomial at t/B."""
    z, w = p[-1], B
    for a in reversed(p[:-1]):
        z = z * t + a * w
        w *= B
    return z


def disk_test(p, x, y, B):
    # Horner at the first quadrant center for p and p', both scaled.
    # The tail comes from a uniform absolute second derivative bound.
    u, v, a, b, T, s = p[-1], 0, 0, 0, 0, 1
    R = x + y + 8
    # Half the absolute second derivative by its coefficient sum.
    for i in range(len(p) - 1, 1, -1):
        T = T * R + abs(p[i]) * comb(i, 2) * s
        s *= B
    s = 1
    for c in reversed(p[:-1]):
        a, b = a * x - b * y + u, a * y + b * x + v
        s *= B
        u, v = u * x - v * y + c * s, u * y + v * x
    require(abs(u) + abs(v) + 64 * T < 8 * max(abs(a), abs(b)), "root disk failed")


def bound_power(p, top):
    """Verify p(t) <= top on [-1,1] by integer local power bounds."""
    todo = [(p, 0)]
    table = [[comb(i, j) for j in range(i + 1)] for i in range(len(p))]
    budget = 50000
    while todo:
        a, depth = todo.pop()
        if a[0] + sum(map(abs, a[1:])) <= top:
            continue
        budget -= 1
        require(budget > 0 and depth < 2048 and a[0] <= top, "continuous bound failed")
        # x = (+/-1+u)/2. Round coefficients down, then add
        # one unit per coefficient to dominate the error at |u|<=1.
        left, right = [0] * len(a), [0] * len(a)
        n = len(a) - 1
        for i, c in enumerate(a):
            if not c:
                continue
            t = c << (n - i)
            for j, q in enumerate(table[i]):
                r = t * q
                right[j] += r
                left[j] += r if (i - j) % 2 == 0 else -r
        for child in (left, right):
            row = [v >> n for v in child]
            row[0] += len(a)
            todo.append((row, depth + 1))


def atoms(z, word, side):
    out = []
    for (x, y), d in zip(z, word):
        if d == 2 * side:
            out.extend(((x, y), (-x, y)))
        elif abs(d) == 1:
            out.append((side * d * x, y))
    return out


def sample(z, B, t):
    require(abs(integer(t)) <= B, "sample out of range")
    return prod(max(abs(t - x) - 8, 0) ** 2 + (y - 8) ** 2 for x, y in z)


def axis(z):
    return prod((abs(x) + 8) ** 2 + (y + 8) ** 2 for x, y in z)


def factor_bound(group, B, scale, top, point):
    """Relative to the unknown true value of the squared bin at zero."""
    require(len(group) > 0, "empty group")
    integer(top, scale)
    p = [1]
    for x, y in group:
        e = 16 * (B + abs(x) + y) + 128
        p = convolution(p, [x * x + y * y + e, -2 * B * x, B * B])
    at0 = prod((abs(x) - 8) ** 2 + (y - 8) ** 2 for x, y in group)
    poly = [(c * scale << 40) // at0 for c in p]
    poly[0] += len(poly)
    bound_power(poly, top << 40)
    return max(Q(1), Q(sample(group, B, point), axis(group)))


def screen(p, z, B, t, upper, S):
    """An integer outer interval for the signed slope sum."""
    require(0 < integer(t) <= B, "positive reflected sample required")
    val = polynomial_value(p, t, B)
    require(val > 0, "sample at a zero")
    width = ceiling((upper * p[0] * B ** (len(p) - 1) / val - 1) * S * B / t)
    coeff = []
    for x, y in z:
        q = (x - 8) ** 2 + (y - 8) ** 2 + t * t
        r = (x + 8) ** 2 + (y + 8) ** 2 + t * t
        den = q * q - (2 * t * (x + 8)) ** 2
        require(den > 0, "choose a closer reflected sample")
        lo = (4 * B * (x - 8) * S) // r
        hi = -(-(4 * B * (x + 8) * q * S) // den)
        mid = (4 * x * B * S) // (x * x + y * y)
        width += max(mid - lo, hi - mid)
        coeff.append(mid)
    return coeff, width


def third_rows(a):
    # Two columns for the zero parity. The code is base three in big-endian order.
    cols = [[], []]
    for d in product((-1, 0, 1), repeat=len(a)):
        code, m = 0, 0
        for x, t in zip(a, d):
            code = code * 3 + t + 1
            m += x * t
        cols[d.count(0) % 2].append((m, code))
    for part in cols:
        part.sort()
    return cols


def ordered(a, parity):
    """Sorted ternary half sums using a heap on two quarter lists."""
    cut = len(a) // 2
    first, second = third_rows(a[:cut]), third_rows(a[cut:])
    factor = 3 ** (len(a) - cut)
    queue = []
    for flag in (0, 1):
        j = flag ^ parity
        if second[j]:
            for s, code in first[flag]:
                queue.append((s + second[j][0][0], j, 0, s, code))
    heapify(queue)
    while queue:
        value, j, i, s, c = heappop(queue)
        yield value, c * factor + second[j][i][1]
        i += 1
        if i < len(second[j]):
            heappush(queue, (s + second[j][i][0], j, i, s, c))


def unpack(n, code):
    d = [0] * n
    for j in reversed(range(n)):
        code, k = divmod(code, 3)
        d[j] = k - 1
    return d


def residue_words(a, width, limit):
    """All parity-compatible words in a thin strip, up to reflection."""
    from collections import deque

    for parity in (0, 1):
        small, large = a[1::2], a[0::2]
        outer = ordered(tuple(-x for x in large), parity)
        source = ordered(small, parity)
        head = next(source, None)
        window = deque()
        for s, idx in outer:
            if not window and head is None:
                break
            while window and window[0][0] < s - width:
                window.popleft()
            while head is not None and head[0] <= s + width:
                if head[0] >= s - width:
                    window.append(head)
                    require(len(window) <= limit, "wide strip")
                head = next(source, None)
            for _, j in window:
                d = [0] * len(a)
                d[::2], d[1::2] = unpack(len(large), idx), unpack(len(small), j)
                if d[::-1] <= [0] * len(a):
                    yield d


def completions(d):
    free = [i for i, t in enumerate(d) if not t]
    require(len(free) % 2 == 0, "wrong parity")
    # Swapping bins, then reflecting, reverses just the paired choices.
    for group in combinations(free, len(free) // 2):
        if not group or free[0] in group:
            yield [v if v else 2 if i in group else -2 for i, v in enumerate(d)]


def check_word(word, m):
    require(type(word) is list and len(word) == m, "bad word length")
    require(all(integer(x) in (-2, -1, 1, 2) for x in word), "invalid symbol")
    require(word.count(2) == word.count(-2), "unbalanced bins")
    return word


def input_check(doc, expected):
    require(doc["format"] == "pqsp-reflection-1", "bad format")
    poly = coefficients(expected)
    require(coefficients(doc["polynomial"]) == poly, "input mismatch")
    z = doc["centers"]
    m = len(z)
    require(
        1 <= m
        and len(poly) == 4 * m + 1
        and poly[0] > 0
        and poly[-1] > 0
        and not any(poly[1::2]),
        "expected a positive even response of degree 4m",
    )
    B = 1 << integer(doc["bits"], 32)
    S = 1 << integer(doc["precision"], 16)
    D = lcm(*(a.denominator for a in poly))
    p = [int(c * D) for c in poly]
    for i, (x, y) in enumerate(z):
        integer(x, 9)
        integer(y, 9)
        require(
            all((x - u) ** 2 + (y - v) ** 2 > 16**2 for u, v in z[:i]),
            "overlapping quartet disks",
        )
        disk_test(p, x, y, B)
    # Verify p(0) is a global maximum by proving (p(x)-p(0))/x^2 <= 0.
    bound_power([c << 64 for c in p[2:]], 0)
    return p, z, B, S


def check(doc, expected, limit=100000, require_complete=True):
    p, z, B, S = input_check(doc, expected)
    best = check_word(doc["best"], len(z))
    top = doc["upper"]
    points = doc["points"]
    require(len(top) == len(points) == 2, "two certificates required")
    lows = [
        factor_bound(atoms(z, best, h), B, S, t, v)
        for t, v, h in zip(top, points, (1, -1))
    ]
    lo, hi = prod(lows), Q(prod(top), S * S)
    require(1 <= lo <= hi, "inconsistent interval")
    report = dict(
        bounds=(lo, hi), partitions=comb(2 * len(z), len(z)) // 2, patterns=0, checked=0
    )
    if doc["stage"] == "candidate":
        require(not require_complete, "incomplete search")
        return report
    require(doc["stage"] == "winner", "bad stage")
    a, minimum = screen(p, z, B, doc["t"], hi, S)
    width = integer(doc["width"], minimum)
    rows = {}
    for word, x, y in doc["cuts"]:
        k = tuple(check_word(word, len(z)))
        require(
            k not in rows and abs(integer(x)) <= B and abs(integer(y)) <= B, "bad cut"
        )
        rows[k] = (x, y)
    found = False
    for d in residue_words(a, width, limit):
        report["patterns"] += 1
        for word in completions(d):
            report["checked"] += 1
            require(report["checked"] <= limit, "too many survivors")
            if word == best:
                found = True
                continue
            require(tuple(word) in rows, "uncovered split")
            x, y = rows.pop(tuple(word))
            f, g = atoms(z, word, 1), atoms(z, word, -1)
            require(
                sample(f, B, x) * sample(g, B, y) * hi.denominator
                >= axis(f) * axis(g) * hi.numerator,
                "failed competitor lower bound",
            )
    require(found and not rows, "winner missing or extraneous cuts")
    return report


def display(bounds, exact=False):
    """Report the excess over one with directed decimal rounding."""
    result = []
    for q, direction in zip(bounds, (ROUND_FLOOR, ROUND_CEILING)):
        x = q - 1
        ctx = Context(prec=13, rounding=direction)
        result.append(
            exact_text(x)
            if exact
            else str(ctx.divide(Decimal(x.numerator), Decimal(x.denominator)))
        )
    return " and ".join(result)


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument("input")
    a.add_argument("proof")
    a.add_argument("--limit", type=int, default=100000)
    a.add_argument("--exact", action="store_true")
    args = a.parse_args()
    result = check(read(args.proof), read(args.input), args.limit)
    print(
        "Winner proved for",
        result["partitions"],
        "partitions,",
        result["patterns"],
        "ternary patterns,",
        result["checked"],
        "representatives",
    )
    print("K^2 - 1 between", display(result["bounds"], args.exact))


if __name__ == "__main__":
    main()
