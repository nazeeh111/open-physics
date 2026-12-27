#!/usr/bin/env python3
"""Rebuild or verify the ring benchmarks and expanded controls, one case at a time."""
from argparse import ArgumentParser
import csv
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path

from ring_check import parse, read, require, verify
from replay import decimal, interval, shots


# A row gives the projection, width, number of exceptions, order, centering
# and the requested controls. Each row uses radii 0, c and 2c.
SETS = (
    (1, 2, 1, 8, "1/32", "direct"),
    (1, 3, 1, 9, "1/32", "direct"),
    (1, 2, 1, 16, "1/32", "direct"),
    (2, 2, 1, 4, "1/32", "both"),
    (2, 2, 1, 8, "1/32", "both"),
    (2, 3, 1, 6, "1/32", "both"),
    (2, 2, 1, 12, "1/32", "lp"),
    (2, 2, 1, 16, "1/32", "lp"),
    (2, 4, 2, 8, "1/32", "lp"),
    (2, 2, 1, 64, "4058939/268435456", ""),
    (2, 2, 1, 256, "1271921/268435456", ""),
    (2, 2, 1, 1024, "363409/268435456", ""),
    (2, 2, 1, 4096, "113565/268435456", ""),
    (1, 2, 1, 1024, "151679/67108864", ""),
    (1, 2, 1, 4096, "197105/268435456", ""),
    (1, 4, 2, 512, "850015/134217728", ""),
    (2, 4, 2, 512, "272555/67108864", ""),
    (2, 8, 4, 1024, "74113/16777216", ""),
    (1, 3, 1, 513, "544303/134217728", ""),
    (2, 3, 1, 513, "544305/268435456", ""),
)


def cases():
    for d, k, p, m, c, controls in SETS:
        for t in (0, 1, 3 if k == 3 and not controls else 2):
            yield f"u{d}-k{k}-m{m}-r{t}", [d, k, p, m, c, str(t*Q(c))], controls


def expanded(src):
    from algebra import add, mul, power, scale
    from cases import cheb
    d, k, p, m, c, r = parse(src)
    require(m <= 24, "only expand controls")
    t = cheb(d)
    raw = mul(power(scale(add(t, [1]), Q(1, 2)), 2*p//d),
              add(power(add(t, [-c]), 2*m), [r**(2*m)]))
    return scale(raw, 1/((1-c)**(2*m)+r**(2*m)))


def direct_control(poly, k, prefix, result, build):
    from verify import check, read as load
    out = prefix.with_suffix(".direct.json")
    if build:
        from solve import advance, create, resume
        if out.exists():
            doc, data, previous = resume(out, poly, k)
            if previous["status"] == "partial":
                advance(doc, data, out, None)
        else:
            doc, data = create(poly, k, bits=160, accuracy=44, gap=30, sample=128)
            advance(doc, data, out, None)
    ans = check(load(out), poly, k, complete=True)
    a, b = ans["optimal_squared"]
    c, d = result["K_squared"]
    require(a <= d and b >= c, "independent expanded solver disagrees")
    return dict(control=ans["status"], nodes=ans["nodes"], direct_bytes=out.stat().st_size)


def lp_control(poly, k, prefix, result, build, warm):
    from basis import appendix, reflect
    from basis_check import identity, verify_lp
    from verify import read as load
    out = prefix.with_suffix(".lp.json")
    depth = result["cap"]
    row = {}
    for key, fun in (("appendix", appendix), ("reflection", reflect)):
        _, a, h = identity(poly, k, list(fun(poly, k).items()))
        row[key+"_depth"] = h
        row[key+"_A"] = decimal(a)
    proof = load(out) if out.exists() else {}
    for weighted in (False, True):
        key = "paid" if weighted else "unit"
        if build and key not in proof:
            from basis import certificate, reprice
            from solve import save
            old = warm.get((k, depth, weighted)) if k*depth > 20 else None
            found = None if old is None else reprice(poly, k, depth, weighted, old)
            proof[key] = found or certificate(poly, k, depth, weighted, adaptive=k*depth > 20)
            verify_lp(poly, k, depth, weighted, proof[key])
            save(proof, out)
        bounds, used, count = verify_lp(poly, k, depth, weighted, proof[key])
        warm[k, depth, weighted] = proof[key]
        if weighted:
            interval(row, "word_W", bounds)
            row["paid_depth"] = used
        else:
            require(bounds[0] == bounds[1], "amplitude LP")
            row["word_A"] = decimal(bounds[1])
            row["word_trials"] = shots(bounds[1])
            row["word_depth"] = used
            row["word_count"] = count
    return row


def benchmark(folder, build=False, stage="all", regenerate=False):
    if build:
        folder.mkdir(parents=True, exist_ok=True)
        (folder/"controls").mkdir(exist_ok=True)
    rows, warm = [], {}
    for name, src, modes in cases():
        if stage == "large" and modes or stage in ("lp", "direct") and modes not in ("both", stage):
            continue
        target, proof = folder/(name+".json"), folder/(name+".proof.json")
        prefix = folder/"controls"/name
        if build:
            from ring import solve
            from solve import save
            if not target.exists():
                save(src, target)
            require(read(target) == src, "case mismatch")
            if not proof.exists():
                doc, _ = solve(src, 64)
                save(doc, proof)
        require(read(target) == src, "unexpected input")
        doc = read(proof)
        res = verify(src, doc, 64)
        if regenerate:
            from ring import solve
            require(solve(src, 64)[0] == doc, "regeneration mismatch")
        row = dict(case=name, degree=res["degree"], k=src[1], cap=res["cap"],
                   method=res["proof"], bytes=proof.stat().st_size)
        interval(row, "direct_A", res["K_squared"])
        interval(row, "direct_W", [(1+res["depth"])*a*a for a in res["K_squared"]])
        for key in ("depth", "trials", "copies", "total_queries", "trace_power", "perturbation_bits"):
            row[key] = res[key]
        row["trace_bias"] = decimal(res["trace_bias"])
        row["response_error_01"] = decimal(res["positive_interval_error"])
        if res["signed_A_bound"] is not None:
            row["word_A_bound"] = decimal(res["signed_A_bound"])
            row["word_trial_bound"] = shots(res["signed_A_bound"])
        if modes:
            poly = expanded(src)
            if stage != "lp" and modes in ("both", "direct"):
                row.update(direct_control(poly, src[1], prefix, res, build))
            if stage != "direct" and modes in ("both", "lp"):
                row.update(lp_control(poly, src[1], prefix, res, build, warm))
        rows.append(row)
        print(name, res["proof"], row["direct_A_hi"], row.get("control", "-"),
              row.get("word_A", "-"), flush=True)
    if stage == "all":
        text = StringIO()
        fields = list(dict.fromkeys(k for row in rows for k in row))
        w = csv.DictWriter(text, fieldnames=fields, lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
        path = folder/"certified.csv"
        if build and not path.exists():
            with path.open("xb") as f:
                f.write(text.getvalue().encode())
        require(path.read_bytes() == text.getvalue().encode(), "stale table")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("folder", type=Path)
    ap.add_argument("--build", action="store_true")
    ap.add_argument("--regenerate", action="store_true")
    ap.add_argument("--stage", choices=("all", "direct", "lp", "large"), default="all")
    ns = ap.parse_args()
    benchmark(ns.folder, ns.build, ns.stage, ns.regenerate)
