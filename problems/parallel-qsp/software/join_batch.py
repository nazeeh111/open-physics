#!/usr/bin/env python3
"""Regenerate or replay the two-bin half-product certificates."""
import argparse
import csv
import io
from pathlib import Path

from bench import key, suite
from join import load_job, search, start
from join_check import verify
from replay import decimal, interval
from reserve_batch import instance
from verify import check, read, require

LARGER = (("entropy", 28, 2, 0), ("lorentz", 30, 2, 3),
          ("cos", 28, 2, 7), ("sin", 29, 2, 7))


def run_case(case, source, answers, build, controls):
    name = key(case)
    file = answers/(name+".json")
    poly, bias = instance(case)
    if build:
        if file.exists():
            doc, data = load_job(file, poly)
            if verify(doc, poly)["status"] == "partial":
                search(doc, data, file)
        else:
            doc, data = start(poly, sample=1024)
            search(doc, data, file)
    doc = read(file)
    result = verify(doc, poly, complete=True)
    core = doc["core"]
    job = core["job"]
    require((job["seed"], job["sample"], job["gap"], job["accuracy"]) ==
            (20261105, 1024, 24, 36) and "reserve" not in job["baselines"],
            "unexpected proposal parameters")
    row = dict(case=name, degree=2*case[1], target_error_upper=decimal(bias),
               partitions=result["partitions"], cuts=result["cuts"],
               strict_survivors=result["strict_survivors"],
               relaxed_survivors=result["relaxed_survivors"],
               status=result["status"], exact=result["winner_proved"],
               proof_bytes=file.stat().st_size)
    interval(row, "K2", result["optimal_squared"])
    if case not in LARGER:
        path = next(base/file.name for base in (source/"results", source/"reserves"/"validation")
                    if (base/file.name).exists())
        old = read(path)
        labels = ("sample", "exchange", "sorted", "stride", "tree")
        require(set(job["baselines"]) == set(labels) and
                set(labels) <= set(old["job"]["baselines"]), "different proposal families")
        require(old["polynomial"] == core["polynomial"] and old["roots"] == core["roots"] and
                all(job[k] == old["job"][k] for k in ("seed","gap","accuracy","sample")) and
                all(job["baselines"][k] == old["job"]["baselines"][k]
                    for k in labels), "unmatched starting data")
        row.update(dfs_nodes=old["job"]["nodes"], dfs_distinct_cuts=len(old["job"]["cuts"]),
                   dfs_bytes=path.stat().st_size)
        if controls:
            lo, hi = check(old, poly, 2, complete=True)["optimal_squared"]
            a, b = result["optimal_squared"]
            require(a <= hi and lo <= b, "disjoint objective intervals")
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("answers", type=Path)
    p.add_argument("--build", action="store_true")
    p.add_argument("--controls", action="store_true",
                   help="also verify all reference search trees and compare their intervals")
    p.add_argument("--only", help="restrict to one case and skip CSV")
    args = p.parse_args()
    parent = Path(__file__).resolve().parent.parent
    require(not (args.answers/"costs.csv").exists() and not
            (args.answers/"comparison.csv").exists(), "use a distinct folder")
    development = [c for c in suite() if c[2] == 2]
    held = [tuple(c) for c in read(parent/"reserves"/"validation-cases.json")]
    cases = development+held+list(LARGER)
    require(len(set(cases)) == 34, "case set")
    if args.build:
        args.answers.mkdir(exist_ok=True, parents=True)
    rows = []
    for case in cases:
        if args.only and key(case) != args.only:
            continue
        print("begin", key(case), flush=True)
        row = run_case(case, parent, args.answers, args.build, args.controls)
        print("verified", row["case"], row["exact"], row["K2_hi"], row["cuts"], flush=True)
        rows.append(row)
    require(rows, "unknown input")
    if not args.only:
        buf = io.StringIO()
        w = csv.DictWriter(buf, list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
        path = args.answers/"search.csv"
        if args.build:
            path.write_bytes(buf.getvalue().encode())
        require(path.read_bytes() == buf.getvalue().encode(), "stale half-product table")


if __name__ == "__main__":
    main()
