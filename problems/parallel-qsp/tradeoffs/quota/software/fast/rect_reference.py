"""Independent small-instance minimum by exact rational Bernstein subdivision.

No quota theorem or rectangle code is used. The output bounds K squared,
the optimum over allocations, which can exceed the best quota lower bound.
"""

import itertools
from fractions import Fraction as F
from functools import cache
from heapq import heappop, heappush
from math import comb, factorial, lcm, prod


def parse(doc):
    if doc["k"] != 2:
        raise ValueError("two slots required")
    roots = []
    for a, h, k in doc["types"]:
        a, h = F(a), F(h)
        if h < 0 or type(k) is not int or k <= 0:
            raise ValueError("positive multiplicities and nonnegative heights required")
        d = lcm(a.denominator, h.denominator)
        c = d + int(d * a)
        # Reparameterize x=-1+2t and clear one denominator per site.
        roots.append(((c * c + int(d * d * h), -4 * c * d, 4 * d * d), k))
    if not 2 <= sum(k for _, k in roots) <= 128 or prod(k + 1 for _, k in roots) > 200000:
        raise ValueError("reference limited to 2..128 occurrences and 200,000 count vectors")
    return tuple(roots)


def coefficients(qs, counts):
    power = [1]
    for q, k in zip(qs, counts, strict=True):
        for _ in range(k):
            nxt = [0] * (len(power) + 2)
            for i, a in enumerate(power):
                for j, b in enumerate(q):
                    nxt[i + j] += a * b
            power = nxt
    d = len(power) - 1
    den = factorial(d)
    weighted = [x * factorial(i) * factorial(d - i) for i, x in enumerate(power)]
    return [sum(comb(k, i) * weighted[i] for i in range(k + 1)) for k in range(d + 1)], den


def split(nums, den):
    left, right = [], []
    level = len(nums) - 1
    while nums:
        shift = len(nums) - 1
        left.append(nums[0] << shift)
        right.append(nums[-1] << shift)
        nums = [u + v for u, v in itertools.pairwise(nums)]
    return (left, den << level), (right[::-1], den << level)


def norm(qs, counts, bits):
    low = F(0)
    heap = []

    def add(nums, den):
        nonlocal low
        low = max(low, F(nums[0], den), F(nums[-1], den))
        heappush(heap, (-F(max(nums), den), nums, den))

    add(*coefficients(qs, counts))
    tolerance = 1 + F(1, 1 << bits)
    while -heap[0][0] > low * tolerance:
        _, nums, den = heappop(heap)
        for block in split(nums, den):
            add(*block)
    return low, -heap[0][0]


def allocations(counts):
    n = sum(counts)
    m = n // 2

    def generate(i, left):
        if i == len(counts):
            if not left:
                yield ()
            return
        for t in range(max(0, left - sum(counts[i + 1 :])), min(left, counts[i]) + 1):
            for tail in generate(i + 1, left - t):
                yield (t, *tail)

    for a in generate(0, m):
        b = tuple(c - u for c, u in zip(counts, a, strict=True))
        if m * 2 < n or a <= b:
            yield a, b


def reference(doc, bits=38):
    qs, counts = zip(*parse(doc), strict=True)

    @cache
    def peak(row):
        return norm(qs, row, bits)

    full = peak(counts)
    prices = []
    for a, b in allocations(counts):
        lo = peak(a)[0] * peak(b)[0] / full[1]
        hi = peak(a)[1] * peak(b)[1] / full[0]
        prices.append((lo, hi, a))
    upper = min(price[1] for price in prices)
    lower = max(F(1), min(price[0] for price in prices))
    possible = [p[2] for p in prices if p[0] <= upper]
    return {
        "lower": lower,
        "upper": upper,
        "possible": possible,
        "rows": len(prices),
        "full": full,
    }
