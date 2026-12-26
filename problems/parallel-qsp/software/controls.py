#!/usr/bin/env python3
"""Matched swap-depth controls and a checked best-of-sample pool for reserve_batch."""
import argparse
import csv
import io
from pathlib import Path

from bench import key, suite
from norms import Domain
from pool import certify as sample_pool
from replay import interval
from reserve import refine
from reserve_batch import instance
from search import Proposals, canonical
from solve import save
from verify import check, read, require


def produce(base, poly):
    original = base["job"]
    data = Domain(base["roots"], original["accuracy"])
    grid = Proposals(data, 2)
    controls = {k: original["baselines"][k] for k in ("sample", "exchange")}
    # The same two and three swap policy starts from the old multistart
    # single-swap result, without seeing a reserve or angular proposal.
    best = canonical(controls["exchange"]["bins"])
    for depth, cap in ((2, 48), (3, 24)):
        if data.n <= cap and data.score(best)*(1 << 20) > (
                (1 << 20)+1)*data.S*data.norm(tuple(range(data.n))).lo:
            best = min((best, refine(grid, best, depth)), key=lambda a: (data.score(a), a))
        controls["matched"+str(depth)] = data.witness(best)
    job = dict(k=2, sample=original["sample"], seed=original["seed"], order=original["order"],
               whole=original["whole"], best=data.witness(best), baselines=controls,
               gap=24, nodes=0, actions=[], cuts=[], accuracy=data.accuracy)
    sample_pool(data, job)
    doc = dict(base, job=job)
    check(doc, poly, 2)
    return doc


def compare(source, dest, case, test, build, regenerate):
    name = key(case)+".json"
    poly, _ = instance(case)
    base = read(((dest/"validation") if test else source)/name)
    path = dest/"controls"/name
    if build and (regenerate or not path.exists()):
        doc = produce(base, poly)
        if path.exists():
            require(doc == read(path), "regenerated controls differ")
        else:
            save(doc, path)
    doc = read(path)
    job = doc["job"]
    require(doc["roots"] == base["roots"] and job["seed"] == 20261105 and
            job["sample"] == 1024 and job["pool"]["gap"] == 24,
            "control parameters")
    require(all(job["baselines"][k] == base["job"]["baselines"][k]
                for k in ("sample", "exchange")), "matched starting proposals")
    verified = check(doc, poly, 2)["baselines"]
    row = dict(case=key(case), cohort="held-out" if test else "development")
    for tag in ("pool", "matched2", "matched3"):
        interval(row, tag+"_K2", verified[tag])
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("answers", type=Path)
    p.add_argument("--build", action="store_true")
    p.add_argument("--regenerate", action="store_true")
    a = p.parse_args()
    if a.regenerate and not a.build:
        p.error("--regenerate requires --build")
    development = [c for c in suite() if c[2] == 2]
    validation = [tuple(c) for c in read(a.answers/"validation-cases.json")]
    if a.build:
        (a.answers/"controls").mkdir(exist_ok=True)
    rows = []
    for case in development+validation:
        row = compare(a.source, a.answers, case, case in validation, a.build, a.regenerate)
        print(row["case"], row["pool_K2_hi"], row["matched3_K2_hi"], flush=True)
        rows.append(row)
    buf = io.StringIO()
    w = csv.DictWriter(buf, list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    path = a.answers/"controls.csv"
    if a.build:
        path.write_bytes(buf.getvalue().encode())
    require(path.read_bytes() == buf.getvalue().encode(), "stale control results")


if __name__ == "__main__":
    main()
