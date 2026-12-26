#!/usr/bin/env python3
"""Optimize a univariate PQSP split and write a replayable proof or DFS checkpoint."""
import argparse
import json
from fractions import Fraction
from pathlib import Path
from tempfile import NamedTemporaryFile

from algebra import isolate
from norms import Domain
from search import initialize, run
from verify import check, read


def large_integers(value):
    """Tag only large internal integers, preserving the compact ordinary JSON."""
    if type(value) is int and value.bit_length() > 2000:
        return {"$pqsp_hex": hex(value)}
    if type(value) in (list, tuple):
        return [large_integers(v) for v in value]
    if type(value) is dict:
        return {key: large_integers(v) for key, v in value.items()}
    return value


def save(record, path):
    path = Path(path)
    with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                            prefix=f".{path.name}.", delete=False) as f:
        json.dump(large_integers(record), f, sort_keys=True, separators=(",", ":"))
        f.write("\n")
        temp = Path(f.name)
    temp.replace(path)


def create(poly, k, bits=128, accuracy=36, gap=24, sample=256, seed=20261105):
    if bits < 16 or accuracy < 8 or k < 1:
        raise ValueError("need >=16 root bits, >=8 norm bits and a positive thread count")
    if type(poly) not in (list, tuple) or not poly:
        raise ValueError("expected a nonempty array of polynomial coefficients")
    if any(type(x) not in (str, int, Fraction) for x in poly):
        raise ValueError("use rational strings or integers, not JSON decimals")
    r = list(map(Fraction, poly))
    proof = isolate(r, bits)
    data = Domain(proof, accuracy)
    job = initialize(data, k, sample, seed, gap)
    return dict(format="pqsp-1", polynomial=list(map(str, r)), roots=proof, job=job), data


def advance(record, data, output, budget, cover=False):
    job = record["job"]
    if cover and not job["actions"]:
        from cover import search
        if search(data, job):
            report = check(record, complete=True)
            save(record, output)
            return report
    status = run(data, record["job"], budget, lambda _: save(record, output))
    report = check(record)
    if report["status"] != status:
        raise ArithmeticError("independent coverage disagreement")
    save(record, output)
    return report


def resume(path, poly=None, k=None):
    record = read(path)
    report = check(record, poly, k)
    job = record["job"]
    data = Domain(record["roots"], job["accuracy"])
    if job["best"] != data.witness(job["best"]["bins"]):
        raise ValueError("incumbent cannot be reproduced")
    if job["whole"] != data.norm(tuple(range(data.n))).report():
        raise ValueError("whole norm cannot be reproduced")
    return record, data, report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path, help="JSON coefficient list, constant term first")
    p.add_argument("output", type=Path)
    p.add_argument("-k", "--threads", type=int, default=2)
    p.add_argument("--nodes", type=int, default=100000, help="additional DFS nodes, -1 for all")
    p.add_argument("--resume", action="store_true", help="verify and continue the existing proof")
    p.add_argument("--reserves", action="store_true",
                   help="seed a new two-thread job with reversible lists and deeper swaps")
    p.add_argument("--cover", action="store_true", help="try a near-unit subset cover for full bins")
    p.add_argument("--bits", type=int, default=128)
    p.add_argument("--accuracy", type=int, default=36, help="bits of relative norm accuracy")
    p.add_argument("--gap", type=int, default=24, help="bits of relative squared-cost accuracy")
    p.add_argument("--sample", type=int, default=256)
    p.add_argument("--seed", type=int, default=20261105)
    args = p.parse_args()
    if args.input.resolve() == args.output.resolve() or args.nodes < -1:
        p.error("specify different files and a node budget >= -1")
    if args.reserves and (args.threads != 2 or args.resume):
        p.error("--reserves applies only when creating a new two-thread job")
    poly = read(args.input)
    if args.resume:
        rec, data, report = resume(args.output, poly, args.threads)
        if report["status"] != "partial":
            print("Already verified", report["status"])
            return
    else:
        if args.output.exists():
            p.error("choose a fresh output or use --resume")
        rec, data = create(poly, args.threads, args.bits, args.accuracy,
                           args.gap, args.sample, args.seed)
    if args.reserves:
        from reserve import seed_incumbent
        seed_incumbent(rec, data)
    if args.cover and (data.n < args.threads or data.n % args.threads):
        p.error("--cover requires equal, nonempty, full bins")
    report = advance(rec, data, args.output, None if args.nodes == -1 else args.nodes, args.cover)
    print(report["status"], report["nodes"], "nodes; optimal K^2 (rounded)",
          *(f"{float(q):.12g}" for q in report["optimal_squared"]))
    print("root object indices by bin", rec["job"]["best"]["bins"])


if __name__ == "__main__":
    main()
