#!/usr/bin/env python3
"""Two exact finite checks for tube-order.tex. Run with Python 3.

The first compares distinct expansions of an actual SU(2) temporal
interface on a four-cycle, including a negative central twist. The
second tests overlapping chessboards on a small Ising comparison.
Neither calculation extrapolates a spectral gap.
"""

from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def sphere_denominator(n):
    """E[h_1^n] denominator before pairing multiplicity, h uniform on S^3."""
    assert n % 2 == 0
    return prod(range(4, 4 + n, 2))


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for first in range(n + 1):
        for tail in compositions(n - first, k - 1):
            yield (first,) + tail


def coordinate_integral(counts, twist):
    """Coefficient in distinct edge couplings by integrating monomials.

    Only the last edge is twisted by a diagonal orthogonal matrix.
    At each sphere the four coordinate powers must all be even.
    """
    inventories = [list(compositions(n, 4)) for n in counts]
    denominator = prod(
        sphere_denominator(counts[v - 1] + counts[v]) for v in range(4)
    )
    total = Q(0)
    for rows in product(*inventories):
        if any(any((a - b) % 2 for a, b in zip(rows[0], row)) for row in rows[1:]):
            continue
        signs = prod(s**n for s, n in zip(twist, rows[3]))
        coefficient = prod(factorial(n) for row in rows for n in row)
        numerator = prod(
            prod(range(1, rows[v - 1][i] + rows[v][i], 2))
            for i in range(4)
            for v in range(4)
        )
        total += Q(signs * numerator, denominator * coefficient)
    return total


def pairings(ends):
    if not ends:
        yield ()
        return
    for i in range(1, len(ends)):
        for tail in pairings(ends[1:i] + ends[i + 1:]):
            yield ((ends[0], ends[i]),) + tail


def residual_coefficients(counts, twists):
    """Enumerate labeled pairings having no simple traversal of the square."""
    edges = [(e, i) for e in range(4) for i in range(counts[e])]
    starts = [(e, i, e) for e, i in edges]
    ends = [(e, i, (e + 1) % 4) for e, i in edges]
    cross = dict(zip(starts + ends, ends + starts))
    choices = [
        list(pairings([p for p in cross if p[2] == v])) for v in range(4)
    ]
    denominator = prod(factorial(n) for n in counts) * prod(
        sphere_denominator(counts[v - 1] + counts[v]) for v in range(4)
    )
    sums = [0] * len(twists)
    for matching in product(*choices):
        next_end = {}
        for pairs in matching:
            for a, b in pairs:
                next_end[a] = b
                next_end[b] = a
        unvisited = set(cross)
        factors = [1] * len(twists)
        while unvisited:
            p = start = next(iter(unvisited))
            path = []
            while True:
                path.append(p[0])
                unvisited.remove(p)
                unvisited.remove(cross[p])
                p = next_end[cross[p]]
                if p == start:
                    break
            if len(path) == 4 and set(path) == {0, 1, 2, 3}:
                break
            for i, twist in enumerate(twists):
                factors[i] *= sum(twist) if path.count(3) % 2 else 4
        else:
            sums = [x + y for x, y in zip(sums, factors)]
    return [Q(x, denominator) for x in sums]


def check_wires():
    # Q_3 = I, -I, or conjugation by i. These are genuine quaternion twists.
    twists = [(1, 1, 1, 1), (-1, -1, -1, -1), (1, 1, -1, -1)]
    residual = {}
    tested = 0
    for counts in product(range(4), repeat=4):
        if any(n % 2 != counts[0] % 2 for n in counts):
            continue  # An odd vertex degree makes both methods vanish.
        residual[counts] = residual_coefficients(counts, twists)
        for index, twist in enumerate(twists):
            predicted = Q(0)
            for m in range(min(counts) + 1):
                rest = tuple(n - m for n in counts)
                ratio = Q(sum(twist) ** m, factorial(m))
                for v in range(4):
                    d = rest[v - 1] + rest[v]
                    ratio /= prod(4 + d + 2 * j for j in range(m))
                predicted += ratio * residual[rest][index]
            direct = coordinate_integral(counts, twist)
            assert predicted == direct, (counts, twist, predicted, direct)
            if counts == (1, 1, 1, 1):
                assert predicted == Q(sum(twist), 4**4)
            tested += 1
    print(f"SU(2) square: {tested} exact monomial / residual-loop comparisons")


def check_chessboards():
    # 4x4 torus, spins +/-1. Equal horizontal neighbors contribute 3,
    # equal vertical neighbors 2, unequal neighbors 1 in either direction.
    def site(x, t):
        return 1 << ((x % 4) + 4 * (t % 4))

    bonds = [
        (site(x, t) | site(x + dx, t + dt), factor)
        for x in range(4)
        for t in range(4)
        for dx, dt, factor in ((1, 0, 3), (0, 1, 2))
    ]
    for width in (1, 2):
        blocks = [
            sum(site(x + dx, t + dt) for dx in range(width + 1) for dt in (0, 1))
            for t in range(4)
            for x in range(0, 4, width)
        ]
        number = len(blocks)
        mass = [0] * (1 << number)
        for config in range(1 << 16):
            weight = prod(k for b, k in bonds if (b & config) in (0, b))
            bad = sum(
                1 << i
                for i, b in enumerate(blocks)
                if (b & config) not in (0, b)
            )
            mass[bad] += weight
        # Superset zeta transform gives every restricted partition function.
        for i in range(number):
            bit = 1 << i
            for mask in range(1 << number):
                if not mask & bit:
                    mass[mask] += mass[mask | bit]
        assert 0 < mass[-1] < mass[0]
        for mask, value in enumerate(mass):
            k = mask.bit_count()
            assert value**number <= mass[-1] ** k * mass[0] ** (number - k)
        print(f"4x4 Ising, {width}x1 cells: {len(mass)} chessboard inequalities")


if __name__ == "__main__":
    check_wires()
    check_chessboards()
