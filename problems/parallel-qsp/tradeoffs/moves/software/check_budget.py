"""Independent arithmetic for the examples and budget formulas.

Run from the checkout or the extracted anc/ directory. Only the finite
calculations here are checked. The inequalities used by budget.py require
the analytical arguments in the paper.
"""

from fractions import Fraction as Q
import json
from pathlib import Path
import re

from budget import plan, prefix


BASE = Path(__file__).resolve().parent.parent
TEX = BASE.parent if BASE.name == "anc" else BASE


def require(value, why):
    if not value:
        raise ArithmeticError(why)


def quadratic(a, b, c):
    """Exact absolute maximum on the interval, for a nonzero quadratic term."""
    xs = [Q(-1), Q(1)]
    t = Q(-b, 2 * a)
    if -1 <= t <= 1:
        xs.append(t)
    return max(abs(a * x * x + b * x + c) for x in xs)


def example():
    # B² Q attains 16 at 1. The second split proves this is the global maximum.
    prescribed = quadratic(1, 4, 3), quadratic(1, Q(5, 2), Q(-3, 2))
    released = quadratic(1, 6, 9), quadratic(1, Q(1, 2), Q(-1, 2))
    require(prescribed == (8, 3) and released == (16, 1), "example factors")
    require(prescribed[0] * prescribed[1] / 16 == Q(3, 2), "prescribed cost")
    require((1 + 3) ** 2 * 2 * Q(1, 2) == released[0] * released[1], "free cost")


def constants():
    # Bounds in the concentration lemma and the stationary-point count.
    require(Q(1, 2) + Q(49, 36) + Q(1, 4) + Q(2, 9) < 3, "local exponent")
    require(2 * 5 * Q(4, 3) ** 4 < 32, "far exponent")
    require(32 * Q(64, 121) ** 32 < Q(1, 2**20), "far coefficient")
    require(13 + 2**9 * 13 * 4 * 2**16 <= 2**32, "degree envelope")
    require(Q(38, 100) - Q(12, 10) * Q(3, 10) == Q(2, 100), "bootstrap")
    require(Q(3, 10) * Q(34, 10) / Q(2, 100) == 51, "oscillation")
    count = Q(1, 16) + Q(3250 * 51 + 12800 // 4 + 1600 // 2, 2**21)
    require(count < Q(15, 100), "unsplit fraction")
    require(5 * count + Q(2, 2**23) < 1, "rational derivative degree")
    r = 2**16
    variation = (2048 + 2) * (
        1 / ((1 - Q(2, r)) * (r**2 - 2)) + (1 + Q(1, r**2 - 2)) / (r - 1)
    )
    require(variation < Q(32, 1000), "split-pair variation")
    require(Q(2, 5) - Q(2, 1000) - variation > Q(3, 10), "strict dip")
    require(Q(3, 20) * Q(25, 3) + Q(1, 49) < Q(4, 3), "rounding to height")


def sums(levels):
    """Compute all budgets by counting the switched roots level by level."""
    totals = [0]
    for d in range(levels):
        totals.append(totals[-1] + 2**d * 4 * (levels - d + 1))
    totals[-1] += 4
    return totals


def check_table():
    source = (TEX / "repair.tex").read_text(encoding="utf-8")
    rows = [x for x in source.splitlines() if x.startswith("Moves ") and "&" in x]
    require(len(rows) == 1, "table missing")
    numbers = [int(s) for s in re.findall(r"\d+", rows[0].split("&", 1)[1])]
    require(numbers == sums(8), "table of move counts")
    return numbers


def compare(m, e, eta, totals):
    doc = plan(m, e, eta)
    l = len(totals) - 1
    n = 2**l
    require(n <= m + 1 < 2 * n, "tree depth")
    require(doc["levels"] == l and doc["tests"] == 3 * n - 4, "geometry")
    j = max(i for i, t in enumerate(totals) if t <= e)
    require(doc["levels_corrected"] == j and doc["moves_used"] == totals[j], "prefix")
    require(doc["moves_sufficient_for_cost_one"] == totals[-1] <= 12 * m, "terminal")
    b = m + totals[-1]
    gap = Q(1, 4 * 65536**l)
    ell = -((-11) // (2 * gap))
    degree = b + 2 * b + 2 * (3 * n - 5) + 64 * b * ell
    require(doc["row_degree"] == degree <= 2**32 * m**17, "degree")
    h = doc["stationary_height"]
    require(h == 0 or (e + 1) * 8**h * 2**21 <= n, "stationary height too large")
    require((e + 1) * 8 ** (h + 1) * 2**21 > n, "stationary height too small")
    lower, upper = Q(doc["log_cost_lower"]), Q(doc["log_cost_upper"])
    require(lower == (Q(3 * l, 10) * eta if e == 0 else
                      max(0, Q(3 * h, 20) - Q(1, 49)) * eta), "lower")
    expect = (l - j) * Q(51, 100) * eta + 220 * eta**3 if j < l else 0
    require(0 <= lower <= upper == expect, "bounds")


def rejected(fun, *args):
    try:
        fun(*args)
    except ValueError:
        return
    raise ArithmeticError("invalid argument accepted")


def main():
    example()
    constants()
    table = check_table()
    print("Example, margins and printed move counts checked", table)
    sample = json.loads((BASE / "cases" / "prefix.json").read_text(encoding="utf-8"))
    require(sample == dict(plan(255, 1000), prefix_costs=table), "sample")
    bad = (
        (plan, 0, 0), (plan, 1, -1), (plan, True, 0), (plan, 2, False),
        (plan, 8, 9, Q(0)), (plan, 3, 0, Q(1, 100)), (plan, 1, 0, 1e-6),
        (prefix, 0, 0), (prefix, 2, -1), (prefix, 2, 3),
    )
    for f, *args in bad:
        rejected(f, *args)
    checks = 0
    for l in [*range(1, 33), 63, 128, 255]:
        n = 2**l
        totals = sums(l)
        # Each prefix and each stationary threshold is tested on both sides.
        budgets = {0}
        for t in totals:
            budgets.update((t, t - 1))
        for h in range(1, l // 3 + 1):
            t = n // (2**21 * 8**h)
            budgets.update((t, t - 1))
        for m in (n - 1, 2 * n - 2):
            for e in sorted(budgets):
                if e >= 0:
                    compare(m, e, Q(1, 10**6) if m == n - 1 else Q(1, 2**120), totals)
                    checks += 1
    print("Verified", checks, "budget cases and rejected", len(bad), "bad inputs")


if __name__ == "__main__":
    main()
