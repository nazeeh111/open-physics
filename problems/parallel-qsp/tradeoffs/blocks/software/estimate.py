"""A rational implementation of the variance-based confidence guarantee.

The inputs to estimate() are 2,829 observed Schur partitions on independent
blocks of 1,200 copies. The built-in checks use deterministic artificial inputs.
"""

from collections import Counter
from fractions import Fraction as Q
from math import prod

from collective import Block, beta
from variance_check import G_HI, N

BLOCK = Block(beta(4, 16), N)
STEPS = 21
ROUNDS = 2829
XI = Q(1, 100) - Q(1, 2**STEPS)
SIGMA2 = G_HI / N
ALPHA = XI / (SIGMA2 + XI**2)
BOUND = 1 - XI * ALPHA / 2


def _bracket(terms):
    """Enclose the positive integer product in [low, high] times 2**scale."""
    low = high = 1
    scale = 0
    for factor, count in terms:
        for _ in range(count):
            low *= factor
            high *= factor
            shift = max(0, high.bit_length() - 96)
            low >>= shift
            high = -((-high) >> shift)
            scale += shift
    return low, high, scale


def compare(data, t):
    """Sign of the estimating equation. Positive means move to the right."""
    if t <= min(data):
        return int(t < max(data))
    if t >= max(data):
        return -1
    upper = []
    lower = []
    for value, count in data.items():
        x = ALPHA * (value - t)
        if not x:
            continue
        a, b = abs(x.numerator), x.denominator
        u = 2 * b * b + 2 * a * b + a * a
        v = 2 * b * b
        if x < 0:
            u, v = v, u
        upper.append((u, count))
        lower.append((v, count))
    a, b, e = _bracket(upper)
    c, d, f = _bracket(lower)
    common = min(e, f)
    if (a << (e - common)) > (d << (f - common)):
        return 1
    if (b << (e - common)) < (c << (f - common)):
        return -1
    # Intersecting brackets need an exact comparison, including ties.
    x = prod(u**j for u, j in upper)
    y = prod(v**j for v, j in lower)
    return (x > y) - (x < y)


def estimate(rows):
    """Accept row lists, preserving repetition counts. Return an exact rational."""
    shapes = Counter()
    for shape in rows:
        key = tuple(shape)
        if not all(type(i) is int for i in key):
            raise ValueError("row lengths must be integers")
        shapes[key] += 1
    data = Counter()
    for shape, count in shapes.items():
        data[BLOCK.score(shape)] += count
    if sum(data.values()) != ROUNDS:
        raise ValueError("expected exactly 2829 partitions")
    left, right = Q(-1), Q(1)
    for _ in range(STEPS):
        mid = (left + right) / 2
        sign = compare(data, mid)
        if sign == 0:
            return mid
        if sign > 0:
            left = mid
        else:
            right = mid
    return (left + right) / 2


def check(cond):
    if not cond:
        raise ArithmeticError("confidence check")


def regression_checks():
    # Saved artificial binary outcomes. Each pair gives a second row and its count.
    # Midpoints were independently obtained by bounding the logarithm in each step.
    for hist, numerator in [
        ([(0, 887), (1, 989), (2, 658), (3, 230), (4, 51), (5, 12), (6, 2)], 57),
        (
            [
                (6, 3),
                (7, 1),
                (8, 12),
                (9, 11),
                (10, 35),
                (11, 54),
                (12, 81),
                (13, 106),
                (14, 147),
                (15, 204),
                (16, 233),
                (17, 259),
                (18, 264),
                (19, 245),
                (20, 246),
                (21, 215),
                (22, 198),
                (23, 145),
                (24, 113),
                (25, 73),
                (26, 49),
                (27, 51),
                (28, 41),
                (29, 17),
                (30, 7),
                (31, 7),
                (32, 1),
                (33, 4),
                (34, 4),
                (35, 2),
                (37, 1),
            ],
            864145,
        ),
    ]:
        rows = (((N - i, i) if i else (N,)) for i, m in hist for _ in range(m))
        check(estimate(rows) == Q(numerator, 2**21))

    # Overlapping enclosures force the exact fallback, including a near tie.
    for epsilon in (Q(0), Q(1, 2**300), Q(-1, 2**300)):
        data = Counter([Q(1, 4), Q(-1, 4) + epsilon])
        check(compare(data, Q(0)) == (epsilon > 0) - (epsilon < 0))
    terms = [(2**191 + 3, 53), (3**87 - 1, 19), (7, 101)]
    lo, hi, shift = _bracket(terms)
    exact = prod(t**m for t, m in terms)
    check(lo << shift <= exact <= hi << shift)


def main():
    regression_checks()
    check(N == 1200 and ROUNDS * N == 3394800)
    check(0 < BOUND < 1 and 40 * BOUND**ROUNDS <= 1 < 40 * BOUND ** (ROUNDS - 1))
    pure = (N,)
    peak = (1164, 36)
    inverse = (2,) * 36 + (1,) * (N - 72)
    check(estimate([pure] * ROUNDS) == 0)
    check(abs(estimate([peak] * ROUNDS) - BLOCK.score(peak)) <= Q(1, 2**STEPS))
    # A positive and a negative score have opposite transformed values at zero.
    check(estimate([peak, inverse] + [pure] * (ROUNDS - 2)) == 0)
    data = Counter({Q(-1, 3): 3, Q(4, 5): 2, Q(-1, 7): 1})
    for t in (Q(-1), Q(-1, 4), Q(1, 5), Q(1)):
        product = Q(1)
        for y in data.elements():
            x = ALPHA * (y - t)
            h = 1 + abs(x) + x * x / 2
            product *= h if x >= 0 else 1 / h
        check(compare(data, t) == (product > 1) - (product < 1))
    for bad in ([pure] * 3, [(N - 1,)] * ROUNDS):
        try:
            estimate(bad)
        except ValueError:
            continue
        raise ArithmeticError("accepted invalid data")
    print("Certified blocks", ROUNDS, "copies", N * ROUNDS)
    print("Two mixed examples, product bounds, bisection and invalid inputs verified.")


if __name__ == "__main__":
    main()
