"""Independent continuous norm checks for the two-site reader.

For small degrees expand the entire squared product, bound its maximum
by rational Bernstein subdivision, and enclose logs by a separate series.
"""

from copy import deepcopy
from fractions import Fraction as Q
from math import comb, lcm
from random import Random

import norms
import universal


def check(test, *why):
    if not test:
        raise ArithmeticError(why)


def controls(zs, d, i):
    # Exactly expand x=2t-1 and convert the power basis to Bernstein form.
    p = [Q(1)]
    for (x, y), copies in zip(zs, (i, d - i), strict=True):
        for _ in range(copies):
            q = [Q(0)] * (len(p) + 2)
            for j, a in enumerate(p):
                q[j] += ((x + 1) ** 2 + y * y) * a
                q[j + 1] -= 4 * (x + 1) * a
                q[j + 2] += 4 * a
            p = q
    b = [
        sum(p[a] * comb(j, a) / comb(2 * d, a) for a in range(j + 1)) for j in range(2 * d + 1)
    ]
    den = lcm(*(a.denominator for a in b))
    return [int(a * den) for a in b], den


def coarsen(row):
    first, last = [row[0]], [row[-1]]
    for _ in range(len(row) - 1):
        row = [a + b for a, b in zip(row[:-1], row[1:], strict=True)]
        first.append(row[0])
        last.append(row[-1])
    n = len(first) - 1
    return [[x << (n - i) for i, x in enumerate(edge)] for edge in (first, last)]


def interval(zs, d, i):
    # Endpoints are samples. Every control bounds contribution on the cell.
    row, den = controls(zs, d, i)
    active = [row]
    low = max(row[0], row[-1])
    for _ in range(120):
        top = max(max(z) for z in active)
        if (top - low) << 92 <= low:
            return Q(low, den), Q(top, den)
        active = [v for z in active if max(z) >= low for v in coarsen(z)]
        low = max(max(z[0], z[-1]) for z in active)
        den <<= 2 * d
    raise ArithmeticError("insufficient independent depth")


def ln2s(x):
    # Sum z^j/j, z=1-1/x in [0,1/2]. Flooring products loses <4
    # units of 2^-160 at each power. The scaled tail is below one.
    S = 1 << 160
    check(1 <= x <= 2, x)
    z = S * (x.numerator - x.denominator) // x.numerator
    v = z
    lower = 0
    for j in range(1, 161):
        lower += v // j
        v = v * z // S
    return Q(lower, S), Q(lower + 801, S)


def price(x):
    if x == 1:
        return Q(0), Q(0)
    y = 0
    while x < 1:
        x *= 2
        y -= 1
    while x > 2:
        x /= 2
        y += 1
    a, b = ln2s(x)
    l, h = ln2s(Q(2))
    return (a + min(y * l, y * h)) / 2, (b + max(y * l, y * h)) / 2


def continuous():
    rng = Random(825823)
    tests = 0
    for z in (
        [(1, 0), (-1, 0)],
        [(0, 1), (0, -1)],
        [(-1, 0), (-1, 0)],
        [(Q(7, 8), Q(1, 8)), (-Q(7, 8), Q(1, 8))],
        [(1, Q(1, 10**30)), (-1, 0)],
    ):
        for d in range(7):
            for i in range(d + 1):
                verify_exact(z, d, i)
                tests += 1
    for _ in range(48):
        d = rng.randrange(1, 9)
        i = rng.randrange(d + 1)
        z = [(Q(rng.randrange(-8, 9), 4), Q(rng.randrange(5), 5)) for _ in range(2)]
        verify_exact(z, d, i)
        tests += 1
    print(tests, "continuous double-sided checks by full polynomial expansion")


def verify_exact(z, d, i):
    roots = [tuple(map(Q, pair)) for pair in z]
    lo, hi = interval(roots, d, i)
    a, b = norms.norm(roots, d, i, 48)
    check(lo > 0 and hi >= lo, a, b, z, d, i)
    check(Q(a, 1 << 48) <= price(lo)[0] <= price(hi)[1] <= Q(b, 1 << 48), z, d, i, a, b, lo, hi)


def misuse():
    p = universal.solve(23, 1, 2, 12)
    bad = deepcopy(p)
    bad["rows"][0][0] = 2
    cases = [
        (p, [(0, 1), (1.0, 0)], 4),
        (p, [("1e30", 0), (1, 0)], 8),
        (p, [(0, True), (1, 0)], 80),
        (p, [(0, 1), (1, 0)], False),
        (p, [(0, 1), (1, 0)], 0),
        (bad, [(0, 1), (1, 0)], 8),
        (p, [("1/00", 0), (1, 0)], 8),
        (p, [(0, 1), (1, 0), (2, 0)], 8),
    ]
    for report, sites, bits in cases:
        try:
            norms.certify(23, 1, 2, 12, report, sites, bits)
        except ValueError:
            continue
        raise ArithmeticError("accepted malformed input")
    print(len(cases), "invalid calls rejected")


def stress():
    # One factor may be empty. Repeated and conjugate roots are allowed.
    for h, z in [
        (10**50, [(1, 0), (-1, 0)]),
        (10**32, [(2, Q(1, 10**25)), (0, 1)]),
        (10**24, [(10**60, 1), (-1, 0)]),
    ]:
        p = universal.solve(h * h - 1, h * h // 3, h, h)
        report = norms.certify(h * h - 1, h * h // 3, h, h, p, z)
        a, b = report["log_K"]
        check(0 <= a <= b and (b - a) << 48 <= 1 << report["denominator_power"])
    print("3 compressed costs certified through degree 10^100 - 1")


if __name__ == "__main__":
    misuse()
    continuous()
    stress()
