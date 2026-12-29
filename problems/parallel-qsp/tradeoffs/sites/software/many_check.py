"""Exact finite checks for the transfer bounds. Only the standard library is used."""

from fractions import Fraction as F
from itertools import combinations, product

# Columns are bounds for S_2 through S_5, two rank orders and the vertex count.
REGIONS = [
    (((0, 8), (0, 3), (0, 8), (0, 5)), "243501", "043512", 8),
    (((0, 4), (3, 4), (0, 4), (0, 3)), "251340", "041352", 27),
    (((0, 4), (3, 4), (0, 4), (3, 5)), "340152", "041253", 19),
    (((0, 4), (3, 4), (4, 6), (0, 5)), "350124", "041235", 17),
    (((0, 4), (4, 6), (0, 6), (0, 5)), "351240", "041352", 22),
    (((4, 8), (3, 6), (0, 6), (0, 5)), "325401", "105423", 17),
    (((0, 8), (3, 6), (6, 8), (0, 5)), "520143", "301254", 8),
    (((0, 8), (6, 9), (0, 5), (0, 5)), "235041", "024153", 12),
    (((0, 5), (6, 9), (5, 6), (0, 5)), "235401", "014523", 20),
    (((0, 5), (6, 9), (6, 8), (0, 5)), "521034", "301245", 12),
    (((5, 8), (6, 7), (5, 8), (0, 5)), "521034", "301245", 16),
    (((5, 8), (7, 9), (5, 6), (0, 5)), "235014", "014235", 14),
    (((5, 8), (7, 8), (6, 8), (0, 5)), "351024", "140235", 13),
    (((5, 8), (8, 9), (6, 8), (0, 5)), "235014", "014235", 6),
]


def check(condition, *details):
    if not condition:
        raise ArithmeticError(*details)


def four_slots():
    ranks = range(4)
    profiles = ((0, 2, 2, 3), (0, 1, 4, 4), (0, 1, 2, 6))
    rules = [
        ((1, 2, 3, 0), (0, 2, 3, 1), (0, 0, 0, 0)),
        ((2, 1, 0, 3), (3, 0, 1, 2), (1, 0, 0, -1)),
    ]
    for p in (0, 2, 4, 8):
        points = [[p * (F(j, 4) - int(i < j)) for i in ranks] for j in ranks]
        if p >= 4:
            points.append([v / 2 for v in points[2]])
        for rule, (pi, rho, extra) in enumerate(rules):
            check(sorted(pi) == sorted(rho) == list(ranks) and sum(extra) == 0, p, rule)
            line = []
            for x in points:
                diff = x[2] + x[3] - max(2, F(p, 2))
                if (rule == 0 and diff > 0) or (rule == 1 and diff < 0):
                    line.append("--")
                    continue
                top = max(
                    sum(max(x[i] + p * extra[i] + a[pi[i]], b[rho[i]]) for i in ranks)
                    for a, b in product(profiles, repeat=2)
                )
                check(top <= max(12, 8 + p), p, rule, x, top)
                line.append(str(top))
            if any(v != "--" for v in line):
                print("Four slots", p, rule + 1, *line)


def solve(rows):
    """Unique intersection of five supporting planes, or None for rank < 5."""
    a = [list(map(F, row)) for row in rows]
    for j in range(5):
        i = next((i for i in range(j, 5) if a[i][j]), None)
        if i is None:
            return None
        a[j], a[i] = a[i], a[j]
        a[j] = [v / a[j][j] for v in a[j]]
        for i in range(5):
            if i != j and a[i][j]:
                a[i] = [u - a[i][j] * v for u, v in zip(a[i], a[j])]
    return tuple(row[-1] for row in a)


def vertices(box):
    # A row represents a.S <= b. S_0 and S_6 are identically zero.
    def row(terms, b):
        return tuple(terms.get(i, 0) for i in range(1, 6)) + (b,)

    rows = [row({i - 1: 1, i: -2, i + 1: 1}, 0) for i in range(1, 6)]
    rows += [row({1: 1, 5: 1}, 6), row({1: 1, 5: -1}, 0)]
    for j, (lo, hi) in enumerate(box, start=2):
        if lo > 0:
            rows.append(row({j: -1}, -lo))
        if hi < j * (6 - j):
            rows.append(row({j: 1}, hi))
    out = set()
    for active in combinations(rows, 5):
        point = solve(active)
        if point is not None and all(
            sum(c * y for c, y in zip(r, point)) <= r[-1] for r in rows
        ):
            out.add((0,) + point + (0,))
    return out


def six_slots():
    # Every closed unit box in the full S_2,...,S_5 rectangle is covered.
    for corner in product(*(range(j * (6 - j)) for j in range(2, 6))):
        check(
            any(
                all(a <= z and z + 1 <= b for (a, b), z in zip(box, corner))
                for box, *_ in REGIONS
            ),
            "uncovered corner",
            corner,
        )
    ranks = range(6)
    profiles = [[max(i, 2 * a if i >= a else 0) for i in ranks] for a in ranks]
    count = 0
    for box, first, second, expected in REGIONS:
        pi, rho = list(map(int, first)), list(map(int, second))
        check(sorted(pi) == sorted(rho) == list(ranks), first, second)
        points = vertices(box)
        check(len(points) == expected, box, len(points), expected)
        maximum = 0
        for s in points:
            x = [s[6 - i] - s[5 - i] for i in ranks]
            for u, v in product(profiles, repeat=2):
                value = sum(max(x[i] + u[pi[i]], v[rho[i]]) for i in ranks)
                maximum = max(value, maximum)
                count += 1
        check(maximum == 27, box, maximum)
    check(count == 7596, count)
    print("Six slots", count, "vertex and profile comparisons")


def labels(k, G, B):
    """Integer representatives of the residue classes with unchanged sum."""
    check(k >= 2 and G >= 0 and B >= 0 and G + B <= k, k, G, B)
    r = [i - B if i < G else i + G if i >= k - B else i for i in range(k)]
    check(sorted(t % k for t in r) == list(range(k)), k, G, B)
    check(sum(r) == k * (k - 1) // 2 and max(r) - min(r) < 2 * k, k, G, B)
    return r


def rank_bound(k, z, G, B):
    """Opposite orders and the zero-mean error simplex, in exact units."""
    A, C = z.numerator, z.denominator
    reps = labels(k, G, B)
    ranks = range(k)
    # Row entries are 2 C k^2 times the transformed profile.
    rows = [
        sorted(k * (C * max(i, 2 * a if i >= a else 0) - 2 * A * reps[i]) for i in ranks)
        for a in ranks
    ]
    top, arg = None, None
    for a, u in enumerate(rows):
        for f in range(a + 1):
            v = rows[f][::-1]
            base = k * sum(map(max, u, v))
            # m positive errors of size (k-m)/k, the others -m/k.
            # The mean-zero perturbation cancels unless it changes the winner.
            near = [x - y for x, y in zip(u, v) if abs(x - y) < 2 * A * k]
            for m in ranks:
                correction = sum(
                    (k - m) * max(2 * A * m - d, 0)
                    if d >= 0
                    else m * max(2 * A * (k - m) + d, 0)
                    for d in near
                )
                if top is None or base + correction > top:
                    top, arg = base + correction, (a, f, m)
    return z * (k - 1) / 2 + F(top, 2 * C * k**3), arg


def lower_family():
    # Scale by 2k, so the wave on the circle has integral period.
    for k in range(28, 28 * 32, 28):
        a, period, pole = 19 * k // 28, 8 * k // 7, 3 * k // 14
        row = [max(i, 2 * a if i >= a else 0) for i in range(k)]

        def w(x, pole=pole, period=period):
            return min((x - pole) % period, (pole - x) % period)

        value = sum(2 * x + w(x + period // 2) - w(x) for x in row)
        check(F(value, 4 * k) == F(23 * k, 56) - F(3, 28), k)
    print("Limiting lower family checked")


if __name__ == "__main__":
    lower_family()
    four_slots()
    six_slots()
