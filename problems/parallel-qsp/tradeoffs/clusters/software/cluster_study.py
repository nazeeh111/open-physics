"""Generate, resume or independently replay the rational root studies."""

import csv
from argparse import ArgumentParser
from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import cache
from io import StringIO
from itertools import product
from math import factorial, lcm, prod
from pathlib import Path

from cluster_check import TARGET_BITS, Logs, dump, load, require, verify


def instances():
    for name, k, q, sites in [
        ("single", 3, 2, [["7/13", 6]]),
        ("two", 3, 4, [[-1, 5], [1, 7]]),
        ("symmetric", 3, 2, [[-1, 2], [0, 2], [1, 2]]),
        ("outside", 2, 2, [[-1, 1], [1, 1], ["-3/2", 1], ["1/7", 1]]),
        ("middle", 3, 3, [["-9/10", 1], ["-2/11", 4], ["1/5", 2], ["9/10", 2]]),
        ("near", 4, 3, [[-1, 2], ["0.02", 6], ["0.999999999999", 3], [1, 1]]),
        ("five", 3, 3, [[-1, 1], ["-7/9", 2], ["-3/11", 1], ["8/15", 3], [1, 2]]),
        (
            "six",
            2,
            3,
            [["-7/3", 1], ["-1/27", 1], ["-1/29", 1], ["1/12", 1], ["9/10", 1], ["7/6", 1]],
        ),
    ]:
        yield name, {"k": k, "q": q, "sites": sites}, {}

    def first(b):
        return [
            [100000000 - t - a - c, t, a, c]
            for t, a, c in zip(b, (1, 1, 0), (1, 0, 0), strict=True)
        ]

    yield (
        "endpoint",
        {
            "k": 3,
            "q": 100000000,
            "sites": [
                ["-0.7071067271617313", 149999999],
                ["0.7071067642984683", 149999998],
                [-1, 2],
                [1, 1],
            ],
        },
        {
            "baseline": first((50000000, 49999999, 49999999)),
            "transfer": first((49999998, 50000003, 49999997)),
        },
    )
    plans = {}
    for tag, right in (("even", (8, 8, 8, 8)), ("shift", (9, 9, 7, 7))):
        for h in range(4):
            plans[tag + str(h + 1)] = [
                [int(j < 2), 16384 - int(j < 2) - r, r - int(j == h), int(j == h)]
                for j, r in enumerate(right)
            ]
    yield (
        "tree",
        {
            "k": 4,
            "q": 16384,
            "sites": [
                [-1, 2],
                ["-0.0021654619260743847", 65502],
                ["0.99984625493005239047", 31],
                [1, 1],
            ],
        },
        plans,
    )


def bernstein(z, row, levels=52):
    """Independent integer enclosure, for the small degree tests only.

    Substitute x=2t-1. The i-th coefficient in t**i (1-t)**(q-i) is
    binom(q,i) times the corresponding Bernstein control value.
    """
    scale = lcm(*(x.denominator for x in z))
    coeff = [1]
    for x, count in zip(z, row):
        center = int(x * scale)
        for _ in range(count):
            coeff = [
                (-scale - center) * u + (scale - center) * v
                for u, v in zip(coeff + [0], [0] + coeff, strict=True)
            ]
    d = sum(row)
    controls = [
        a * factorial(i) * factorial(d - i) << (d * levels) for i, a in enumerate(coeff)
    ]
    den = (scale**d * factorial(d)) << (d * levels)
    stack = [(controls, levels)]
    lower, upper = 0, 0
    while stack:
        values, depth = stack.pop()
        lower = max(lower, abs(values[0]), abs(values[-1]))
        limit = max(map(abs, values))
        if limit <= lower:
            continue
        if depth == 0:
            upper = max(upper, limit)
            continue
        a, b = [values[0]], [values[-1]]
        while len(values) > 1:
            values = [(u + v) // 2 for u, v in zip(values, values[1:])]
            a.append(values[0])
            b.append(values[-1])
        stack.extend(
            [
                (part, depth - 1)
                for part in sorted((a, b[::-1]), key=lambda p: max(map(abs, p)))
            ]
        )
    return Q(lower, den), Q(max(lower, upper), den)


def brute(problem, report):
    """Check every small count matrix directly, with no marginal argument."""
    z = tuple(Q(x) for x, _ in problem["sites"])
    counts = tuple(m for _, m in problem["sites"])
    k, q = problem["k"], problem["q"]

    @cache
    def bound(row):
        return bernstein(z, row)

    options = [row for row in product(*(range(m + 1) for m in counts)) if sum(row) == q]

    def partitions(left, slots):
        if slots == 1:
            yield (left,)
            return
        for row in options:
            remainder = tuple(m - a for m, a in zip(left, row))
            if min(remainder) >= 0:
                for suffix in partitions(remainder, slots - 1):
                    yield (row,) + suffix

    def objective(table):
        return tuple(map(prod, zip(*(bound(row) for row in table))))

    winner = tuple(tuple(r) for r in report["chosen"]["rows"])
    hi = objective(winner)[1]
    lo = hi
    count = other = 0
    for table in partitions(counts, k):
        low, _ = objective(table)
        lo = min(lo, low)
        count += 1
        if low < hi and sorted(table) != sorted(winner):
            other += 1
    require(lo > 0 and hi - lo <= lo / Q(10**21), "Bernstein gap")
    # Cross-check the final displayed log enclosure as well.
    f, g = bound(counts)
    logs = Logs(155)
    left, right = lo / g, hi / f
    lower = logs.ratio(left.numerator, left.denominator)[0]
    upper = logs.ratio(right.numerator, right.denominator)[1]
    u, v = map(Q, report["minimum"]["log_K"])
    require(u * logs.unit <= upper and v * logs.unit >= lower, "Bernstein mismatch")
    return count, other


def compare_large(problem, record):
    """A separate high precision numerical check, outside the proof."""
    report, proof = record["report"], record["witness"]
    with localcontext() as ctx:
        ctx.prec = 92
        z = [Decimal(x) for x, _ in problem["sites"]]
        counts = tuple(m for _, m in problem["sites"])
        n = sum(counts)
        logs = {}

        for raw, _ in proof["peaks"]:
            occupied = [(x, m) for x, m in zip(z, raw) if m]
            poles = {x for x, _ in occupied}
            boundaries = sorted({Decimal(-1), Decimal(1)} | {x for x in poles if abs(x) < 1})

            def slope(y, terms=occupied):
                return sum(m / (y - x) for x, m in terms)

            best = Decimal("-Infinity")
            for a, b in zip(boundaries, boundaries[1:]):
                if a not in poles and slope(a) <= 0:
                    t = a
                elif b not in poles and slope(b) >= 0:
                    t = b
                else:
                    for _ in range(220):
                        t = (a + b) / 2
                        if slope(t) > 0:
                            a = t
                        else:
                            b = t
                    t = (a + b) / 2
                best = max(best, sum(m * abs(t - x).ln() for x, m in occupied))
            logs[tuple(raw)] = best

        def matches(interval, value):
            lower, upper = map(Decimal, interval)
            require(
                lower - Decimal("1e-46") <= value <= upper + Decimal("1e-46"), "decimal check"
            )

        matches(report["log_norm"], logs[counts])
        for name, rows in list(proof["plans"].items()) + [
            ("chosen", report["chosen"]["rows"])
        ]:
            cost = sum(logs[tuple(row)] for row in rows) - logs[counts]
            result = report["chosen"] if name == "chosen" else report["plans"][name]
            matches(result["log_K"], cost)
            matches(result["log_K_over_log_n"], cost / Decimal(n).ln())


def reject_changes(problem, certificate):
    for name in (
        "target",
        "degree",
        "identity",
        "gap",
        "pole",
        "slope",
        "table",
        "duplicate",
        "winner",
        "cost",
        "mode",
        "integer",
        "support",
        "comparison",
    ):
        p, proof = deepcopy(problem), deepcopy(certificate)
        w, s = proof["witness"], proof["report"]
        if name == "target":
            p["sites"][0][0] = "17/4"
        if name == "degree":
            w["plans"]["cyclic"][0][0] += 1
        if name == "identity":
            row = w["plans"]["rebalanced"][0]
            j = next(i for i, v in enumerate(row) if v)
            row[j] -= 1
            row[(j + 1) % len(row)] += 1
        if name == "gap":
            w["peaks"][0][1].pop()
        if name == "pole":
            full = [m for _, m in p["sites"]]
            brackets = next(data for row, data in w["peaks"] if row == full)
            scale = lcm(*(Q(x).denominator for x, _ in p["sites"])) << (
                10 + TARGET_BITS + 4 * sum(full).bit_length()
            )
            brackets[0] = [-scale, -scale]
        if name == "slope":
            full = [m for _, m in p["sites"]]
            brackets = next(data for row, data in w["peaks"] if row == full)
            a, b = brackets[0]
            brackets[0] = [a + 5, b + 5]
        if name == "table":
            w["search"].pop()
        if name == "duplicate":
            w["search"].append(w["search"][0])
        if name == "winner":
            s["chosen"]["name"] = "unknown"
        if name == "cost":
            s["minimum"]["log_K"] = ["0", "0"]
        if name == "mode":
            w["search"] = None
        if name == "integer":
            w["plans"]["cyclic"][0][0] = True
        if name == "support":
            p["sites"][0][0] = p["sites"][1][0]
            proof["problem"] = p
        if name == "comparison":
            w["plans"]["cyclic"] = list(reversed(w["plans"]["cyclic"]))
        try:
            verify(p, proof, True)
        except ValueError:
            continue
        raise ArithmeticError("accepted mutation " + name)


def create(path, data, writing):
    if writing and not path.exists():
        with path.open("x") as file:
            file.write(data)
    require(path.read_text() == data, "file mismatch " + path.name)


def close_case(folder, writing):
    """Deliberate near tie. Its bound must survive a refused exact claim."""
    d = 10**60
    problem = {
        "k": 2,
        "q": 2,
        "sites": [
            ["-9/10", 1],
            ["9/10", 1],
            [f"{9 * d + 1}/{10 * d}", 1],
            [f"{9 * d + 2}/{10 * d}", 1],
        ],
    }
    create(folder / "tie.json", dump(problem), writing)
    target = folder / "tie.proof.json"
    if writing and not target.exists():
        from cluster_solve import solve

        record = solve(problem, True)
        verify(problem, record, True)
        create(target, dump(record), True)
    record = load(target)
    result = verify(problem, record, True)
    proof = result["minimum"]
    require(not proof["exact_choice"], "the near tie should be unresolved at this precision")
    pair = next(row for row in result["chosen"]["rows"] if row[0])
    x = next(Q(site[0]) for site, m in zip(problem["sites"][1:], pair[1:]) if m)
    a = Q(9, 10)
    # Pairing -a with x gives a quadratic whose peak is at the midpoint.
    # The other two roots are positive and their product peaks at -1.
    # The allocation-dependent factor (x+a)^2/(1+x) increases in x.
    ratio = (x + a) ** 2 * (1 + a) / ((2 * a) ** 2 * (1 + x))
    lo, hi = proof["dyadic"]["numerators"]
    width = Q(hi - lo, 1 << proof["dyadic"]["denominator_power"])
    require(1 <= ratio and ratio - 1 <= width <= Q(1, 2**TARGET_BITS), "near tie bounds")
    print("Near tie certified within", width, "in log cost, exact claim withheld")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parents[1] / "cases"
    )
    parser.add_argument(
        "--make", action="store_true", help="fill missing cases and check existing ones"
    )
    args = parser.parse_args()
    if args.make:
        args.root.mkdir(parents=True, exist_ok=True)
    out = StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(
        [
            "case",
            "k",
            "q",
            "sites",
            "labeled_tables",
            "rare_labeled",
            "rare_sorted",
            "verified_rows",
            "cyclic",
            "rebalanced",
            "best",
            "exact_choice",
            "log_K_lower",
            "log_K_upper",
        ]
    )
    total = 0
    for name, problem, plans in instances():
        create(args.root / (name + ".json"), dump(problem), args.make)
        if plans:
            create(args.root / (name + ".plans.json"), dump(plans), args.make)
        target = args.root / (name + ".proof.json")
        if args.make and not target.exists():
            from cluster_solve import solve

            record = solve(problem, True, plans)
            verify(problem, record, True, plans)
            create(target, dump(record), True)
        record = load(target)
        report = verify(problem, record, True, plans)
        optimum = report["minimum"]
        require(optimum["exact_choice"], "no optimality proof for " + name)
        require(
            not plans or optimum["rare_tables"] == optimum["proven_within_table"],
            "inexact table " + name,
        )
        count = ""
        if plans:
            compare_large(problem, record)
            for label, values in sorted(report["plans"].items()):
                print(name, label, *values["log_K_over_log_n"])
            print(name, "optimal rows", report["chosen"]["rows"])
        else:
            count, unresolved = brute(problem, report)
            total += count
            print(name, "direct count tables", count, "close alternatives", unresolved)
        if name == "outside":
            reject_changes(problem, record)
            print("Rejected 14 mutations")

        def ratio(values):
            lo, hi = map(Q, values["log_K_over_log_n"])
            a, b = round(10**12 * lo), round(10**12 * hi)
            require(a == b, "ambiguous rounding")
            return f"{a // 10**12}.{a % 10**12:012}"

        writer.writerow(
            [
                name,
                problem["k"],
                problem["q"],
                len(problem["sites"]),
                count,
                optimum["labeled_rare_tables"],
                optimum["rare_tables"],
                report["peaks"],
                ratio(report["plans"]["cyclic"]),
                ratio(report["plans"]["rebalanced"]),
                ratio(optimum),
                optimum["exact_choice"],
                *optimum["log_K"],
            ]
        )
    create(args.root / "study.csv", out.getvalue(), args.make)
    close_case(args.root, args.make)
    print("Direct labeled count tables", total)
    print(out.getvalue(), end="")


if __name__ == "__main__":
    main()
