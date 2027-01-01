"""Compare all reference answers to independently checked rectangle covers.

Run beside the project's fast directory, or pass --fast PATH. Regeneration
writes only to a new directory and never changes the input fixtures.
"""

import argparse
import csv
import io
import json
import sys
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path

from quota_exact import read, solve

HERE = Path(__file__).resolve().parent
CASES = (
    "cross",
    "odd-gap",
    "notch",
    "window",
    "mixed-flat",
    "odd-flat",
    "interior-flat",
    "interior-gap",
    "three-site",
    "heat-7-28",
    "switch-case",
)
BITS = 52


def check(valid, message):
    if not valid:
        raise ArithmeticError(message)


def audit_witness(doc, result):
    """Exhaust both sides directly. The selected probe may hit a real zero."""
    z = [(F(a), F(h), c) for a, h, c in doc["types"]]
    counts = tuple(c for a, h, c in z)
    d = sum(counts) // 2
    full_lo, full_hi = map(F, result["full_squared_norm"])
    lo, hi = map(F, result["lambda_squared"])
    q = F(result["full_lower_at"])
    check(
        -1 <= q <= 1
        and full_lo <= prod(((q - a) ** 2 + h) ** c for a, h, c in z) <= full_hi,
        "full probe",
    )
    check(1 <= lo <= hi and (hi - lo) * (1 << result["bits"]) <= 1, "accuracy target")
    w = result["witness"]
    if lo == 1:
        check(w is None, "unexpected witness")
        return 0
    x, y = map(F, (w["x"], w["y"]))
    ids = set(w["group"])
    check(
        -1 <= x <= 1
        and -1 <= y <= 1
        and sum(counts[i] for i in ids) == 2 * w["quota"] + 1,
        "probe or quota",
    )
    u = [(x - a) ** 2 + h for a, h, c in z]
    v = [(y - a) ** 2 + h for a, h, c in z]
    hits = [0, 0]
    for row in product(*(range(n + 1) for n in counts)):
        if sum(row) != d:
            continue
        branch = int(sum(row[i] for i in ids) > w["quota"])
        p, r = (v, u) if branch else (u, v)
        value = prod(
            a**k * b ** (n - k) for a, b, n, k in zip(p, r, counts, row, strict=True)
        )
        check(value >= lo * full_hi, "invalid strict lower witness")
        hits[branch] += 1
    check(min(hits) > 0, "missing class")
    return sum(hits)


def write_or_check(target, data, generate):
    if generate:
        with target.open("xb") as stream:
            stream.write(data)
    check(target.read_bytes() == data, "record mismatch at " + str(target))


def run(fast, target, generate):
    sys.path.insert(0, str(fast))
    from rect_audit import independent
    from rect_check import decimal, summary, verify
    from rect_reference import norm, parse, reference

    if generate:
        target.mkdir()
    rows = []
    for name in CASES:
        base = HERE if name == "switch-case" else fast / "cases"
        doc = read(base / (name + ".json"))
        record = read(base / (name + ".proof.json"))
        old = verify(doc, record)
        check(old["complete"], "rectangle comparison is incomplete")
        r = solve(doc, BITS)
        lo, hi = map(F, r["lambda_squared"])
        check(
            old["lower"] <= hi and lo <= old["upper"], "disjoint Lambda squared bounds"
        )
        check(
            r["status"] == ("strict" if old["lower"] > 1 else "unit"),
            "different decision",
        )
        tested = audit_witness(doc, r)
        if r["degree"] <= 14:
            # The independent Bernstein routine clears a common scale.
            types = parse(doc)
            numerators, counts = zip(*types, strict=True)
            scale = prod(p[2] ** k for p, k in types) / F(4 ** sum(counts))
            l, h = norm(numerators, counts, BITS + 20)
            a, b = map(F, r["full_squared_norm"])
            check(a * scale <= h and b * scale >= l, "disjoint full norms")
        if name == "window":
            check(lo <= F(27, 4) <= hi, "known exact optimum")
        if name == "switch-case":
            check(
                len(r["contenders"]) == 1 and r["contenders"][0]["kind"] == "switch",
                "expected one surviving switch candidate",
            )
            band = summary(old)
            checks = independent(
                doc, record, F(band["Lambda_lo"]), F(band["Lambda_hi"])
            )
            allocation = reference(doc, bits=70)
            check(
                F("1.3118125867581102") ** 2
                <= allocation["lower"]
                <= allocation["upper"]
                <= F("1.3118125867581103") ** 2
                and allocation["possible"] == [(0, 0, 1, 0, 1)],
                "unexpected allocation minimum",
            )
            print(
                "Independent switch check, rows, odd groups, squares, slope checks, depth",
                *checks,
            )
        write_or_check(
            target / (name + ".json"),
            (json.dumps(r, sort_keys=True, indent=2) + "\n").encode(),
            generate,
        )
        c = r["counts"]
        row = {
            "case": name,
            "n": r["degree"],
            "method": r["method"],
            "status": r["status"],
            "Lambda_lo": decimal(lo, False, 16),
            "Lambda_hi": decimal(hi, True, 16),
            "rectangle_bits": old["bits"],
            "squares": old["squares"],
            "graphs": c["switch_graphs"],
            "rows": c["rows"],
            "arcs": c["arc_equations"],
            "candidates": sum(c["candidate_boxes"].values()),
            "contenders": len(r["contenders"]),
            "tested_rows": tested,
        }
        rows.append(row)
        print(
            name,
            r["status"],
            row["Lambda_lo"],
            row["Lambda_hi"],
            "witness rows",
            tested,
            flush=True,
        )
    stream = io.StringIO()
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    write_or_check(target / "results.csv", stream.getvalue().encode(), generate)
    print("Verified", len(rows), "algebraic covers and rectangle comparisons.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fast", type=Path, default=HERE.parent / "fast")
    cli.add_argument(
        "--make", type=Path, help="save regenerated reports in a fresh directory"
    )
    args = cli.parse_args()
    run(args.fast, args.make if args.make else HERE / "records", args.make is not None)
