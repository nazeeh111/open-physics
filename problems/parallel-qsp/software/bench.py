#!/usr/bin/env python3
"""Rebuild the benchmark artifacts in a specified directory. Safe to resume by case."""
import argparse
from pathlib import Path
from time import perf_counter

import basis
from basis_check import verify_lp, identity
from cases import transform
from cover import search
from pool import certify
from solve import advance, create, resume, save
from verify import check, read, require


def suite():
    # Fields are family, D, k, parameter. No tunable distributions.
    return [("moment", (24-k)//2, k, 1) for k in (2, 4, 6, 8)]+[("entropy", d, k, 0) for d in (12, 24) for k in (2, 3)]+[
        ("gauss", 12, 2, 2), ("gauss", 24, 2, 4), ("cos", 16, 2, 4),
        ("cos", 20, 2, 6), ("lorentz", 16, 2, 1), ("lorentz", 24, 2, 2),
        ("notch", 4, 2, 0), ("amplify", 6, 2, 0), ("pair", 8, 2, 0), ("triple", 8, 2, 0), ("cheb", 4, 3, 0),
        ("cheb", 16, 2, 0), ("power", 16, 2, 0), ("ripple", 16, 2, 0)]


def key(case):
    return "-".join(map(str, case))


def direct(path, case):
    poly = transform(*case)
    name, d, k, _ = case
    use_cover = (name, d, k) == ("entropy", 24, 3)
    gap = 32 if use_cover else 24
    if path.exists():
        rec, data, report = resume(path, poly, k)
        require((rec["job"]["sample"], rec["job"]["seed"], rec["job"]["gap"]) ==
                (1024, 20261105, gap), "unexpected benchmark parameters")
        if report["status"] != "partial" and "pool" in rec["job"]:
            return
    else:
        rec, data = create(poly, k, sample=1024, gap=gap)
        report = None
    if report is None or report["status"] == "partial":
        if use_cover:
            require(search(data, rec["job"]), "no small cover")
        else:
            advance(rec, data, path, None)
    certify(data, rec["job"])
    check(rec, poly, k, complete=True)
    save(rec, path)


def mixtures(path, case):
    poly = transform(*case)
    _, d, k, _ = case
    m = (d+k-1)//k
    if path.exists():
        records = read(path)
    else:
        records = {"appendix": [[list(w), str(a)] for w, a in basis.appendix(poly, k).items()]}
    identity(poly, k, records["appendix"])
    for depth in (m, 2*m):
        for weighted in (False, True):
            label = f"{depth}-{int(weighted)}"
            if label not in records:
                records[label] = basis.certificate(poly, k, depth, weighted)
                verify_lp(poly, k, depth, weighted, records[label])
                save(records, path)
            else:
                verify_lp(poly, k, depth, weighted, records[label])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new or resumable result directory")
    parser.add_argument("--only", choices=list(map(key, suite())))
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for case in suite():
        if args.only and args.only != key(case):
            continue
        start = perf_counter()
        print("begin", key(case), flush=True)
        direct(args.out/(key(case)+".json"), case)
        mixtures(args.out/(key(case)+".lp.json"), case)
        print("checked", key(case), f"{perf_counter()-start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
