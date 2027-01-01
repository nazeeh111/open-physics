"""Exact stress tests for the adaptive split, the integrated counts and ties."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from assign import check, partition, split
from examples import roots


def check_cut(row, scale, a):
    n = len(row)
    stats = {"cells": 0, "swaps": 0, "depth": 0, "trace": []}
    chosen, other = split(row, scale, a, stats=stats)
    check(sorted(chosen + other) == row, "all entries assigned")
    selected = Counter(chosen)
    original = Counter(row)
    levels = [0]
    for t in sorted(original):
        levels.append(levels[-1] + n * selected[t] - a * original[t])
    check(levels[-1] == 0 and max(levels) - min(levels) < 3 * n, "interval counts")
    minimum = -((-2 * n) // min(a, n - a))
    prior = {}
    for i, j, left, right, den, before, after, running in stats["trace"]:
        # Integrate each jump separately up to the right boundary.
        actual = n * sum(min(right - left, max(0, right - den * t)) for t in chosen)
        actual -= a * sum(min(right - left, max(0, right - den * t)) for t in row)
        check(actual == after, "reconstructed cell integral")
        check(prior.get(den, 0) + after == running, "class prefix")
        check(before <= 0 and after * prior.get(den, 0) <= 0, "chosen sign")
        check(abs(running) <= n * (right - left), "class discrepancy")
        prior[den] = running
        buckets = Counter((8 * (den * t - left)) // (right - left) for t in row[i:j])
        check(buckets[0] + buckets[1] >= minimum, "left quarter")
        check(buckets[6] + buckets[7] >= minimum, "right quarter")
        check(min(buckets[h] for h in (0, 3, 4, 7)) < minimum, "terminal cell")
    return stats["cells"], stats["swaps"], stats["depth"]


def sharp(s):
    row = []
    for site, count in zip((-751, -249, 249, 499, 501, 751),
                           (5, 2*s - 3, 6, 2*s - 8, 2, 2*s - 2)):
        row.extend([site] * count)
    n = 6 * s
    a = 3 * (s - 1)
    stats = {"cells": 0, "swaps": 0, "depth": 0, "trace": []}
    chosen, other = split(row, 1000, a, stats=stats)
    count = lambda r: sum(0 < z <= 499 for z in r)
    check(stats["cells"] == stats["swaps"] == 2, "two cells and swaps")
    check(count(chosen) == s + 1 and count(row) == 2*s - 2, "subinterval")
    error = count(chosen) - F(a, n) * count(row)
    check(error == 3 - F(1, s), "near-sharp count discrepancy")
    lo, hi, left, right, den, area, _, _ = stats["trace"][1]
    check(F(area, den * n * 1000) == -F(749, 1000) + F(1499, 1000 * s),
          "second cell before the exchanges")
    return error


def check_tree():
    row, scale = roots("cubic", 2053)
    expected = {2053: (822, 78, 66), 822: (411, 32, 14),
                1231: (411, 34, 30), 820: (410, 30, 13)}
    leaves = []

    def visit(items):
        if len(items) in (410, 411):
            leaves.append(items)
            return
        take, count, swaps = expected.pop(len(items))
        stats = {"cells": 0, "swaps": 0, "depth": 0}
        left, right = split(items, scale, take, stats=stats)
        check((stats["cells"], stats["swaps"]) == (count, swaps), "tree labels")
        visit(left)
        visit(right)
    visit(row)
    check(not expected and leaves == partition(row, scale, 5)[0], "complete tree")
    print("cubic tree", list(map(len, leaves)))


def main():
    check_tree()
    rng = Random(8521)
    tests = total = swaps = deepest = 0
    for scale in (2, 8, 64, 2**50):
        for n in (2, 3, 4, 5, 17, 23, 48, 79, 161, 219, 512):
            for _ in range(4):
                row = sorted(rng.randrange(1 - scale, scale) for _ in range(n))
                for a in {n // 2, (n + 4) // 5, 4 * n // 5}:
                    c, w, d = check_cut(row, scale, a)
                    tests, total, swaps, deepest = tests + 1, total + c, swaps + w, max(deepest, d)
    print("single cuts", tests, "terminal cells", total, "swaps", swaps, "depth", deepest)
    tries = 0
    for n in range(2, 50):
        row = [rng.randrange(-999, 1000) for _ in range(n)]
        for k in range(2, n + 1):
            parts, _ = partition(row, 1000, k)
            counts = [len(p) for p in parts]
            check(len(counts) == k and max(counts) - min(counts) <= 1, "balanced sizes")
            tries += 1
    print("all widths through degree 49", tries)
    cases = list(range(16, 101)) + [128, 511, 1024, 4096]
    values = [sharp(s) for s in cases]
    print("sharp family", len(values), "largest discrepancy", max(values))


if __name__ == "__main__":
    main()
