#!/usr/bin/env python3
"""Recompute or independently replay the two-bin reserve comparison."""
import argparse
import csv
import io
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

from algebra import power
from bench import key, suite
from cases import transform, bias
from replay import interval, decimal
from reserve import certify
from solve import advance, create, resume, save
from verify import check, read, require


def instance(case):
    kind, d, k, param = case
    if kind != "sin":
        return transform(*case), bias(*case)
    require(d % 2 and k == 2 and param > 0, "odd sine degree required")
    p = [Q((-1)**(j//2)*param**j, factorial(j)) if j % 2 else Q(0)
         for j in range(d+1)]
    r = Q(param**(d+2), factorial(d+2))
    return power(p, 2), r*(2+r)


def compare(source, answers, case, test, build, regenerate):
    name = key(case)+".json"
    poly, err = instance(case)
    original = (answers/"validation"/name) if test else source/name
    if test and build:
        if not original.exists():
            doc, data = create(poly, 2, bits=128, accuracy=36, gap=24, sample=1024)
            advance(doc, data, original, None)
        else:
            doc, data, summary = resume(original, poly, 2)
            if summary["status"] == "partial":
                advance(doc, data, original, None)
    base = read(original)
    opt = check(base, poly, 2, complete=True)
    require(base["job"]["sample"] == 1024 and base["job"]["seed"] == 20261105,
            "different baseline proposal counts")
    path = answers/name
    if build and (regenerate or not path.exists()):
        doc, counts, _ = certify(poly, base["roots"], accuracy=32)
        result = {"feasible": doc, "proposals": list(counts)}
        if path.exists():
            require(result == read(path), "regeneration differs")
        else:
            save(result, path)
    result = read(path)
    doc = result["feasible"]
    require(doc["roots"] == base["roots"], "root boxes changed")
    report = check(doc, poly, 2)
    require(doc["job"]["actions"] == [] and doc["job"]["nodes"] == 0, "unexpected search")
    require(set(report["baselines"]) ==
            {"angles", "cutoff", "reserved", "single", "depth2", "depth3"},
            "missing baseline")
    require(doc["job"]["best"] == doc["job"]["baselines"]["depth3"], "incumbent")
    row = dict(case=key(case), cohort="held-out" if test else "development",
               degree=2*case[1], target_error_upper=decimal(err),
               reserve_proposals=result["proposals"][0], finalists=result["proposals"][1])
    interval(row, "opt2", opt["optimal_squared"])
    for tag in ("sample", "exchange"):
        interval(row, tag+"2", opt["baselines"][tag])
    for tag in ("angles", "cutoff", "reserved", "single", "depth2"):
        interval(row, tag+"_K2", report["baselines"][tag])
    interval(row, "final2", report["achieved_squared"])
    a, b = report["achieved_squared"]
    lo, hi = opt["optimal_squared"]
    require(a <= b and lo <= hi and lo <= b, "inconsistent intervals")
    interval(row, "ratio2", (max(Q(1), a/hi), b/lo))
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source", type=Path, help="original results directory")
    ap.add_argument("answers", type=Path, help="reserve benchmark directory with validation-cases.json")
    ap.add_argument("--build", action="store_true", help="generate missing cases and write CSV")
    ap.add_argument("--regenerate", action="store_true", help="also check identical proposals with --build")
    ap.add_argument("--only", help="a case name, skipping the table")
    a = ap.parse_args()
    if a.regenerate and not a.build:
        ap.error("--regenerate requires --build")
    if a.source.resolve() == a.answers.resolve() or (a.answers/"costs.csv").exists():
        ap.error("use a separate directory")
    development = [case for case in suite() if case[2] == 2]
    validation = [tuple(c) for c in read(a.answers/"validation-cases.json")]
    cases = development+validation
    require(len(set(cases)) == len(cases), "duplicate cases")
    if a.build:
        (a.answers/"validation").mkdir(exist_ok=True)
    rows = []
    for case in cases:
        if a.only and key(case) != a.only:
            continue
        print("begin", key(case), flush=True)
        row = compare(a.source, a.answers, case, case in validation, a.build, a.regenerate)
        print("verified", row["case"], row["final2_hi"], row["ratio2_hi"], flush=True)
        rows.append(row)
    require(rows, "unknown case")
    if not a.only:
        buf = io.StringIO()
        w = csv.DictWriter(buf, list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
        path = a.answers/"comparison.csv"
        if a.build:
            path.write_bytes(buf.getvalue().encode())
        require(path.read_bytes() == buf.getvalue().encode(), "stale table")


if __name__ == "__main__":
    main()
