"""Exact tests of relative entropy for adaptive stopping.

At widths k=4 and q=2 or 3 enumerate every rule which chooses a first
allocation and, for each of the three possible observations, either
stops or chooses any second allocation. Compare direct two-state path
relative entropy with a one-step upper bound times expected duration.
This tests finite instances of a general inequality proved in the paper.
"""

from fractions import Fraction as F
from itertools import product
from math import ceil, floor

import erased

SCALE = 1 << 110


def require(value, message):
    if not value:
        raise ArithmeticError(message)


def atom(a, b):
    """Dyadic bounds on a log(a/b), allowing either sign."""
    u = (a - b) / (a + b)
    require(abs(u) < F(1, 4), "log range")
    n = 15
    partial = 2 * a * sum(u ** (2 * j + 1) / (2 * j + 1) for j in range(n))
    radius = 2 * a * abs(u) ** (2 * n + 1) / ((2 * n + 1) * (1 - u * u))
    return floor(SCALE * (partial - radius)), ceil(SCALE * (partial + radius))


def total(pairs):
    lo = hi = 0
    for a, b in pairs:
        l, u = atom(a, b)
        lo += l
        hi += u
    return lo, hi


def trial(q, table, u):
    x = 1 - u / q
    return erased.channel(q, table, (x, 1 - x))[0]


def audit(q):
    laws = []
    for t in erased.tables(q, 4):
        first = trial(q, t, F(21, 40))
        second = trial(q, t, F(211, 400))
        pairs = list(zip(first, second, strict=True))
        require(len(pairs) == 3 and min(first + second) > 0, "law")
        laws.append(pairs)
    # The bound is computed independently of the path log intervals.
    cost = max(sum((a - b) ** 2 / (2 * min(a, b)) for a, b in law) for law in laws)
    conditional = [total(law) for law in laws]
    count = early = 0
    for index, law in enumerate(laws):
        # Branch zero stops. Every other branch continues with one of the tables.
        options = []
        for a, b in law:
            branches = [(atom(a, b), F(0), (F(0), F(0)))]
            for j, other in enumerate(laws):
                joint = total([(a * x, b * y) for x, y in other])
                branches.append((joint, a, tuple(a * t for t in conditional[j])))
            options.append(branches)
        for path in product(*options):
            lo = sum(part[0][0] for part in path)
            hi = sum(part[0][1] for part in path)
            duration = 1 + sum(part[1] for part in path)
            lo2 = conditional[index][0] + sum(part[2][0] for part in path)
            hi2 = conditional[index][1] + sum(part[2][1] for part in path)
            require(max(lo, lo2) <= min(hi, hi2), "conditional decomposition")
            require(0 < lo <= hi <= SCALE * cost * duration, "expected duration bound")
            count += 1
            early += duration < 2
    require(count == len(laws) * (len(laws) + 1) ** 3, "enumeration")
    print(q, "cap,", len(laws), "tables,", count, "policies,", early, "can stop early")
    return count, early


if __name__ == "__main__":
    results = [audit(q) for q in (2, 3)]
    print(sum(r[0] for r in results), "exact expected-duration checks")
