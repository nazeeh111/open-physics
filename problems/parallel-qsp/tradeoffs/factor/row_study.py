"""Check small row certificates against all labeled allocations.

Use only exact rational arithmetic in the reference computation.
Run with python3 -BSO row_study.py. No files are written.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import prod
from random import Random

import factor

# isort: split
# factor adds the sibling solver and reader directories to the import path.
from routing import inventory
from row_model import Model, verify
from row_search import solve
from trials import logarithmic

insist = factor.insist


def fixtures(count):
    """Small real and nonreal sites with an independent endpoint formula."""
    rng = Random(1055223)
    for _ in range(count):
        k = rng.randrange(2, 6)
        q = rng.randrange(1, 5)
        n = k * q if rng.randrange(4) else rng.randrange(1, k * q + 1)
        count = rng.randrange(1, min(n, 6) + 1)
        totals = [1] * count
        for _ in range(n - count):
            totals[rng.randrange(count)] += 1
        zs = rng.sample(range(-6, 7), count)
        heights = [str(Q(rng.choice([0, 0, 1, 2, 7]), 10)) for _ in totals]
        entries = [[str(Q(x, 10)), h, t] for x, h, t in zip(zs, heights, totals, strict=True)]
        frac = max((max(i % k, k - i % k) for i in totals if i % k), default=0)
        yield dict(
            k=k,
            q=q,
            quadratics=entries,
            radius=str(rng.choice([q, 1, Q(frac, k), Q(k - 1, k)])),
        )


def reference(problem):
    """Enumerate weak compositions without the solver's row bounds."""
    k, q, radius = problem["k"], problem["q"], Q(problem["radius"])
    data = problem["quadratics"]
    target = tuple(t[-1] for t in data)
    values = [[(Q(a) - x) ** 2 + Q(h) for a, h, _ in data] for x in (-1, 1)]

    def norm(row):
        return max(prod(d**m for d, m in zip(v, row, strict=True)) for v in values)

    possible = [
        [j for j in range(min(q, t) + 1) if abs(k * j - t) <= k * radius] for t in target
    ]
    rows = {v: norm(v) for v in product(*possible) if sum(target) - (k - 1) * q <= sum(v) <= q}

    @lru_cache(None)
    def visit(left, amounts):
        if left == 1:
            return (1, rows[amounts]) if amounts in rows else (0, None)
        count = 0
        best = None
        for u, score in rows.items():
            residual = tuple(a - b for a, b in zip(amounts, u, strict=True))
            if min(residual) < 0 or sum(residual) > (left - 1) * q:
                continue
            num, low = visit(left - 1, residual)
            count += num
            if low is not None:
                if best is None or score * low < best:
                    best = score * low
        return count, best

    labeled, best = visit(k, target)
    insist(best is not None, "no allocation in reference study")
    return rows, norm(target), labeled, best


def check_budget(run, report, full, rows, truth):
    """Check finite divisors, gain and trial budget against the exact costs."""
    budget = run["budget"]
    compiled = budget["finite_divisors"]
    gain = Q(1, full)
    for row in run["rows"]:
        lo, hi = map(Q, row["norm"])
        divisor = Q(row["divisor"])
        exact = rows[tuple(row["counts"])]
        insist(lo**2 <= exact <= hi**2 and hi == divisor, "bad slot norm interval")
        gain *= divisor ** (2 * row["times"])
    lo, hi = map(Q, run["full_norm"])
    insist(lo**2 <= full <= hi**2, "bad full norm")
    val = Q(compiled["score"])
    l, h = map(Q, compiled["gain"])
    insist(l <= val <= gain <= h and val > 0, "bad gain")
    error = 1 - val / gain
    insist(0 <= error <= Q(compiled["bias_upper"]), "compensation bound")

    # log(40)=5log(2)+log(5/4). Truncated positive series plus tail.
    def ln(t):
        return 2 * (sum(t**j / j for j in range(1, 64, 2)) + t**65 / (65 * (1 - t * t)))

    risk = 5 * ln(Q(1, 3)) + ln(Q(1, 9))
    k = sum(u["times"] for u in report["rows"])
    for scale, bias, b in ((truth, 0, budget), (val, error, compiled)):
        slack = Q(1, 40) - bias
        n = Q(b["range_runs"])
        insist(slack > 0 and n * slack**2 >= 2 * risk * scale**2, "budget too small")
        insist(
            n * k == Q(b["copies"])
            and n * k * budget["depth_upper"] == Q(b["walk_calls_upper"]),
            "resource conversion",
        )


def study(n):
    stats = Counter()
    digest = sha256()
    for case, p in enumerate(fixtures(n)):
        digest.update((factor.encode(p) + "\n").encode())
        rows, full, count, best = reference(p)
        pool = inventory(p)
        bits = 40
        limit = 256
        model = Model(p, pool, bits, limit)
        # The reader may remove a row that cannot leave enough room
        # for the other k-1 slots. The reference filters such rows here.
        expect = {
            u
            for u in rows
            if all(
                m - x <= (p["k"] - 1) * p["q"] for x, m in zip(u, pool.values(), strict=True)
            )
        }
        insist(set(model.rows) == expect and len(model.rows) == len(expect), "legal rows")
        stats["inputs"] += 1
        stats["labeled_tables"] += count
        stats["slots_enumerated"] += len(expect)
        stats["with_slack"] += sum(pool.values()) < p["k"] * p["q"]
        stats["tight_radius"] += Q(p["radius"]) < 1
        stats["at_least_four_sites"] += len(pool) >= 4
        for name, cap in (("rows", limit), ("cyclic", None)):
            cert = solve(p, pool, bits, cap)
            rpt = verify(p, pool, cert, bits, cap)
            score = prod(rows[tuple(u)] ** t for t, u in cert["slots"])
            if rpt["exact_choice"]:
                insist(score == best, ("false optimum", case, name, p))
            if (
                name == "rows"
                and len(pool) <= 5
                and Q(p["radius"]) < 1
                and sum(pool.values()) == p["k"] * p["q"]
            ):
                insist(rpt["complete"], ("nonintegral support in the five-site case", p))
                stats["small_saturated_boxes"] += 1
            out = logarithmic(rpt, p["k"], tuple(factor.DEFAULT_POLICY.values()), bits)
            factor.totals(out["budget"], p["k"])
            for point, key in ((score / full, "chosen"), (best / full, "minimum")):
                for field, power in (("K", 1), ("K2", 2), ("K4", 4)):
                    lo, hi = map(Q, out[key][field])
                    insist(
                        lo**2 <= point**power <= hi**2, (case, name, key, field, "cost bracket")
                    )
            check_budget(out, rpt, full, rows, score / full)
            stats[name + "_" + rpt["criterion"]] += 1
            stats[name + "_achieved_minimum"] += score == best
            if cert["dual"] and cert["dual"]["isolate"]:
                stats["isolation_proofs"] += 1
        if case and case % 64 == 0:
            print("Checked", case, "inputs", flush=True)
    return dict(input_sha256=digest.hexdigest(), **stats)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int, nargs="?", default=512)
    args = parser.parse_args()
    if args.count <= 0:
        parser.error("use a positive count")
    print(factor.encode(study(args.count)))
