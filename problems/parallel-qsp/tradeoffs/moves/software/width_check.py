"""Exact stress checks on the all-width instance and recursive bundle budgets."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
from random import Random

K = 65536
ETA = Q(1, 10**6)
DELTA = Q(1, 2 * K)
UNIT = 1 << 92
RANDOM = Random(190)


def check(ok, *message):
    if not ok:
        raise ArithmeticError(message)


def half_series(x):
    """Outward fixed-point enclosure for arctanh((x-1)/(x+1)), x in [1,2]."""
    check(1 <= x <= 2, "mantissa", x)
    z = (x - 1) / (x + 1)
    den = UNIT * 2**20
    a = z * den // 1
    b = a + 1
    al, ah = a, b
    left = right = 0
    for i in range(42):
        left += al // (2 * i + 1)
        right += -(-ah // (2 * i + 1))
        al = al * a * a // (den * den)
        ah = -(-ah * b * b // (den * den))
    tail = Q(9, 8 * 85 * 3**85)
    return left, -(-(right + tail * den) // 1)


TWO = half_series(Q(2))


@lru_cache(None)
def log_mod(distance2):
    """Enclose log(sqrt(distance2)) in integer units 2^-92."""
    power = distance2.numerator.bit_length() - distance2.denominator.bit_length()
    x = distance2 * Q(2) ** (-power)
    if x < 1:
        power -= 1
        x *= 2
    lo, hi = half_series(x)
    lo += power * TWO[int(power < 0)]
    hi += power * TWO[int(power > 0)]
    return lo // (1 << 20), -(-hi // (1 << 20))


def layout(m):
    L = (m + 1).bit_length() - 1
    base = Q(1, 4)
    radius = base * Q(1, K) ** (L - 1)
    root = 1 - sum(base * Q(1, K) ** d for d in range(L)) + DELTA * radius
    nodes = {1: (root, base)}
    for v in range(1, 2**L):
        c, r = nodes[v]
        nodes[2 * v] = c - r, r / K
        nodes[2 * v + 1] = c + r, r / K
    tests = [nodes[v][0] for v in range(2**L, 2 ** (L + 1))]
    check(tests[-1] == 1 + DELTA * radius, "boundary construction")
    tests[-1] = Q(1)
    delta = radius / (2 * K)
    check(all(y - x >= 3 * delta for x, y in zip(tests, tests[1:])), "tests not separated")
    check(min(tests) >= -1 and max(tests) <= 1, "outside")
    roots = []
    for v in range(1, m + 1):
        c, r = nodes[min(v, 2**L)]
        shift = ETA * r if v < 2**L else Q(0)
        roots.extend(((c, r), (c + shift, r)))
    check(len(roots) == 2 * m and all(-1 <= x <= 1 and r >= delta for x, r in roots), "input")
    return L, tests, roots, delta


def root_data(m):
    L, tests, roots, delta = layout(m)
    mat = []
    for x in tests:
        mat.append([log_mod((x - c) ** 2 + r * r) for c, r in roots])
    return L, tests, roots, delta, mat


def uniform(m):
    L, tests, roots, delta, mat = root_data(m)
    rows = []
    high = []
    low = []
    for sub in mat:
        low.append(sum(p[i % 2] * (1 - 2 * (i % 2)) for i, p in enumerate(sub)))
        high.append(sum(p[1 - i % 2] * (1 - 2 * (i % 2)) for i, p in enumerate(sub)))
    check(low[-1] >= max(high[:-1]) + Q(96, 100) * ETA * UNIT, "right-end margin", m)
    check(min(low) >= -Q(51, 100) * ETA * L * UNIT, "negative gain", m)
    check(max(high) <= Q(51, 100) * ETA * L * UNIT, "positive gain", m)
    for x in [1, 1 - delta, 1 - delta / 2]:
        dy = sum(
            (1 - 2 * (i % 2)) * (x - c) / ((x - c) ** 2 + r * r)
            for i, (c, r) in enumerate(roots)
        )
        check(dy > 0, "derivative", m)
    minval = Q(0)
    total = 0
    if m <= 7:
        rows = combinations_with_replacement(range(2 * m), m)
    else:
        rows = [tuple([v] * m) for v in range(2 * m)]
        rows += [tuple(RANDOM.randrange(2 * m) for _ in range(m)) for _ in range(128)]
        rows += [tuple(2 * j + RANDOM.randrange(2) for j in range(m)) for _ in range(128)]
    full = [sum(p[1] for p in row) for row in mat]
    lower = [tuple(p[0] for p in row) for row in mat]
    threshold = Q(2, 5) * ETA * L * UNIT
    for chosen in rows:
        residual = max(2 * sum(w[i] for i in chosen) - t for w, t in zip(lower, full))
        check(residual >= threshold, "row obstruction", m, chosen, residual)
        if not total or residual < minval:
            minval = residual
        total += 1
    if m <= 7:
        check(total == comb(3 * m - 1, m), "missed an indexed count vector", m)
    print(
        "M",
        m,
        "tests",
        len(tests),
        "row vectors",
        total,
        "floor(10^4 min S/(eta L))",
        minval * 10**4 // (ETA * L * UNIT),
    )
    return total


def controls():
    check(
        2 + 128 / (1 - Q(128, K)) + 2 * ETA * 129 / 3 / (1 - Q(128, K)) < 132,
        "sibling coefficient",
    )
    check(
        Q(1, 40) - Q(35, 6400) - ETA / 64 - 132 * (1 + ETA) / K > Q(1, 320) + Q(2, 5) * ETA,
        "dominant case",
    )
    check(
        Q(1, 5) - Q(1, 8) - Q(132, K) * Q(9, 8) > Q(1, 320) + Q(2, 5) / 8, "zero-total dominant"
    )
    check(Q(45, 100) - Q(132 * 9, K) > Q(8, 320) + Q(2, 5), "zero-total small")
    check(Q(1, 5) - Q(2, 100) / (1 - ETA / 100) - Q(255, 3000) > Q(9, 100), "odd width")
    check(Q(1, 8 * K) - Q(10, K * K) > 0, "endpoint derivative margin")
    # A geometric path bound for recursive bundles. One exact free dimension
    # test per possible number of fractional entries is enough.
    for n in range(100, 10001):
        check(n // 2 + 3 * (6 * n // 100) < 3 * n // 4, "floating stage", n)
    check(1 + 2**10 * 8 * 2**16 <= 2**32, "degree scale")
    count = 0
    for k in list(range(2, 1025)) + [2**128 - 1, 2**128, 2**128 + 1, 10**1000]:
        for M in (1, 2, 37, 1201):
            # At one level of the reverse path all sizes differ by at most one.
            # Maximize the retained ancestor weight among the possible children.
            p = k
            levels = {k: Q(0)}
            while max(levels) > 1:
                nxt = {}
                for p, t in levels.items():
                    choices = [1] if p == 1 else [p // 2, (p + 1) // 2]
                    for a in choices:
                        v = (
                            t + Q(-(-((2 * M * p - 1).bit_length() * (1 << 64)) // a), 1 << 64)
                            if p > 1
                            else t
                        )
                        nxt[a] = max(nxt.get(a, Q(0)), v)
                levels = nxt
            check(levels[1] <= 14 * (2 * M - 1).bit_length(), "path", k, M)
            count += 1
    print(count, "width/size tests of all path budgets and 9901 stage bounds")


if __name__ == "__main__":
    controls()
    total = sum(uniform(m) for m in [1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 21, 31])
    print(total, "checked rows")
