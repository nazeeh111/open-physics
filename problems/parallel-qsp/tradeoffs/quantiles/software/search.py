"""Exact rational reference implementation of the optional dyadic shell search.

The direct grid products are intended for small examples.
Root coordinates are integer numerators over one common positive denominator.
"""

from collections import Counter
from fractions import Fraction
from math import prod

from assign import check, split


def moves(values, scale, end, selected, depth):
    """List feasible index exchanges near one endpoint. Empty tuple means none."""
    supply = {}
    for i, x in enumerate(values):
        distance = scale - end * x
        if not 0 <= distance < scale:
            continue
        j = 1
        while j <= depth + 1 and (distance << j) < scale:
            j += 1
        # Index depth+2 includes endpoints and the closest unresolved sites.
        supply.setdefault((j, selected[i]), []).append(i)
    yield ()
    for j in range(1, depth + 3):
        for r in range(1, depth + 3):
            if j == r:
                continue
            use = supply.get((j, True), [])
            obtain = supply.get((r, False), [])
            for amount in range(1, min(depth, len(use), len(obtain)) + 1):
                yield tuple(use[:amount] + obtain[:amount])


def grid_norm(values, scale, n):
    """Use exact angular grid values; n is the parent degree."""
    d = len(values)
    top, bottom = 0, 1
    for i in range(-8 * n, 8 * n + 1):
        base = (8 * n)**2 + i * i
        t = scale * 16 * n * i
        a = prod(abs(t - u * base) for u in values)
        b = (scale * base) ** d
        if a * bottom > top * b:
            top, bottom = a, b
    return Fraction(top, bottom)


def choose(values, scale, take):
    """Search the full two-endpoint trial family. Preserve the order at ties."""
    n = len(values)
    depth = (n - 1).bit_length()
    left, _ = split(values, scale, take)
    bag = Counter(left)
    initial = []
    for v in values:
        flag = bag[v] > 0
        initial.append(flag)
        bag[v] -= int(flag)
    options = [list(moves(values, scale, e, initial, depth)) for e in (-1, 1)]
    best = None
    trials = 0
    for first in options[0]:
        for second in options[1]:
            trials += 1
            selected = initial[:]
            for j in first + second:
                selected[j] = not selected[j]
            lrow = [x for x, yes in zip(values, selected) if yes]
            rrow = [x for x, yes in zip(values, selected) if not yes]
            check(len(lrow) == take, "child degree")
            count = (len(first) + len(second)) // 2
            raw = grid_norm(lrow, scale, n) * grid_norm(rrow, scale, n)
            if not count:
                start = raw
            score = (1 << count) * raw
            if best is None or score < best:
                best, pair, swaps, finish = score, (lrow, rrow), count, raw
    check(start >= best > 0, "score")
    return pair, {"trials": trials, "swaps": swaps, "grid_gain": start / finish}


def partition(root_numerators, denominator, k):
    values = sorted(root_numerators)
    n = len(values)
    check(isinstance(denominator, int) and denominator > 0, "denominator")
    check(all(isinstance(x, int) and abs(x) <= denominator for x in values), "roots")
    check(isinstance(k, int) and 2 <= k <= n, "width")
    q, extra = divmod(n, k)
    sizes = [q + int(i < extra) for i in range(k)]
    stats = []

    def visit(row, targets):
        if len(targets) == 1:
            check(len(row) == targets[0], "leaf degree")
            return [row]
        mid = len(targets) // 2
        (left, right), data = choose(row, denominator, sum(targets[:mid]))
        stats.append(data)
        return visit(left, targets[:mid]) + visit(right, targets[mid:])

    parts = visit(values, sizes)
    check(sorted(x for row in parts for x in row) == values, "root allocation")
    return parts, stats


def verify():
    """Two endpoint-root examples and a nested split with repeated sites."""
    for n, total, expected in ((16, 64, 14060519), (20, 81, 17679539)):
        row = [-n, *range(3 - n, n - 1, 2), n]
        parts, records = partition(row, n, 2)
        rec = records[0]
        gain = rec["grid_gain"]
        check(rec["trials"] == total and rec["swaps"] == 1, "trial counts")
        check(round(gain * 10**6) == expected, "rounded grid gain")
        check(any(-n in group and n in group for group in parts), "paired markers")
        print("degree", n, "trials", total, "exchanges", rec["swaps"],
              "unpenalized grid gain", f"{expected // 10**6}.{expected % 10**6:06d}")
    row = [-16, -16, -5, -1, -1, 0, 1, 4, 4, 4, 16]
    groups, data = partition(row, 16, 5)
    check(list(map(len, groups)) == [3, 2, 2, 2, 2], "unequal degrees")
    print("repeated sites and endpoints", list(map(len, groups)), "cuts", len(data))


if __name__ == "__main__":
    verify()
