"""Deterministic balanced factors of a sorted real root list.

Root coordinates are integers divided by a common positive denominator.
The allocation does not use parameters of a density or an estimate of noise.
"""

from bisect import bisect_left
from collections import defaultdict


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def cells(roots, scale, h):
    """Yield accepted terminal cells in physical order, with half-open ties."""
    # Dyadic cells are half open and start at [-1,1).
    # Use [a/den,b/den) in the same coordinate as integer site numerators.
    def accepted(i, j, a, b, den):
        if j - i < 2 * h:
            return False
        return (roots[i + h - 1] * 4 * den < 3 * a + b and
                roots[j - h] * 4 * den >= a + 3 * b)

    n = len(roots)
    if not accepted(0, n, -scale, scale, 1):
        return
    work = [(0, n, -scale, scale, 1)]
    while work:
        i, j, a, b, den = work.pop()
        cut = -((-(a + b)) // (2 * den))
        mid = bisect_left(roots, cut, i, j)
        l = (i, mid, 2 * a, a + b, 2 * den)
        r = (mid, j, a + b, 2 * b, 2 * den)
        if accepted(*l) and accepted(*r):
            work.extend((r, l))
        else:
            yield (i, j, a, b, den)


def split(roots, scale, take, *, balance=True, stats=None):
    """Choose a prescribed fraction using count rounding and local exchanges."""
    n = len(roots)
    check(0 < take < n, "bad prescribed size")
    bits = [((i + 1) * take) // n - (i * take) // n for i in range(n)]
    if balance:
        h = -((-2 * n) // min(take, n - take))
        # G has denominator n. Its cell integral has denominator n * den * scale.
        running = defaultdict(int)
        for i, j, a, b, den in cells(roots, scale, h):
            g = (i * take // n) * n - i * take
            value, cursor = 0, a
            for u in range(i, j):
                value += g * (roots[u] * den - cursor)
                g += bits[u] * n - take
                cursor = roots[u] * den
            value += g * (b - cursor)
            initial = value
            check(abs(initial) <= n * (b - a), "initial area")
            swaps = 0
            before = running[den]
            check(value <= 0, "ordered cut starts with nonpositive area")
            if before * value > 0:
                # Move selected entries left until the area is nonnegative.
                source_bit = 0
                left = [u for u in range(i, j)
                        if bits[u] == source_bit and 4 * den * roots[u] < 3 * a + b]
                right = [u for u in range(i, j)
                         if bits[u] != source_bit and 4 * den * roots[u] >= a + 3 * b]
                check(min(len(left), len(right)) >= 2, "quarter availability")
                while before * value > 0:
                    u, v = left[-1 - swaps], right[swaps]
                    value += (bits[v] - bits[u]) * (roots[v] - roots[u]) * den * n
                    bits[u], bits[v] = bits[v], bits[u]
                    swaps += 1
                    check(swaps <= 2, "swap bound")
            running[den] += value
            check(max(abs(value), abs(running[den])) <= n * (b - a), "area bound")
            if stats is not None:
                stats["cells"] += 1
                stats["swaps"] += swaps
                stats["depth"] = max(stats["depth"], den.bit_length() - 1)
                if "trace" in stats:
                    stats["trace"].append([i, j, a, b, den, initial, value, running[den]])

    left = [x for x, chosen in zip(roots, bits) if chosen]
    right = [x for x, chosen in zip(roots, bits) if not chosen]
    total = 0
    for chosen in bits:
        total += n * chosen - take
        check(-n < total <= 2 * n, "prefix discrepancy")
    check(total == 0 and len(left) == take, "cut degree")
    return left, right


def partition(root_numerators, denominator, k, *, balance=True):
    """Return k sorted factors with the larger degrees first, and finite statistics."""
    roots = sorted(root_numerators)
    n = len(roots)
    check(isinstance(denominator, int) and denominator > 0, "integer denominator")
    check(all(isinstance(x, int) and abs(x) < denominator for x in roots), "root list")
    check(isinstance(k, int) and 2 <= k <= n, "width")
    q, extra = divmod(n, k)
    sizes = [q + int(i < extra) for i in range(k)]
    stats = {"cells": 0, "swaps": 0, "depth": 0}

    def visit(items, degrees):
        if len(degrees) == 1:
            check(len(items) == degrees[0], "factor degree")
            return [items]
        j = len(degrees) // 2
        cut = sum(degrees[:j])
        check(5 * min(cut, len(items) - cut) >= len(items), "cut proportion")
        left, right = split(items, denominator, cut, balance=balance, stats=stats)
        return visit(left, degrees[:j]) + visit(right, degrees[j:])

    factors = visit(roots, sizes)
    check(sorted(x for row in factors for x in row) == roots, "root preservation")
    return factors, stats
