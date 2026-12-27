#!/usr/bin/env python3
"""Produce and replay compact filter proofs and small power-basis controls."""
import argparse
import csv
import io
import json
from pathlib import Path

from quartic_check import need, parse, read, verify
from replay import decimal, interval


CASES = {
    "pure": [1, 1, 0, 0],
    "simple-zero": [3, 1, 5, 0],
    "symmetric-notch": [4, 4, -4, 1],
    "lifted-notch": [5, 2, -2, 1],
    "shifted-floor": [6, 1, "-1/2", "1/8"],
    "quadratic-touch": [3, 1, 2, 1],
    "separate-offsets": [4, 2, 4, 1],
    "smooth-odd": [5, 1, 1, 1],
    "positive-minimum": [6, 2, -1, 5],
    "long-notch": [256, 4, -4, 1],
    "long-floor": [4096, 64, -64, 17],
    "binary-negative": [10**18+1, 4, -4, 1],
    "binary-positive": [10**18, 10, 9, 1],
}


def expanded(src):
    from algebra import add, mul, scale
    from cases import cheb
    m, A, B, C = parse(src)
    need(m <= 6, "small controls only")
    t = cheb(m)
    v = mul(t, t)
    return scale(add(add(scale(mul(v, v), A), scale(v, B)), [C]), 1/max(C, A+B+C))


def controls(src, path, r, build):
    from basis_check import verify_lp
    from verify import check, read as load
    m = src[0]
    p = expanded(src)
    direct = path.with_suffix(".direct.json")
    dual = path.with_suffix(".lp.json")
    if build:
        from solve import advance, create, resume, save
        from basis import certificate
        if not direct.exists():
            doc, data = create(p, 2, bits=160, accuracy=48, gap=32, sample=128)
            advance(doc, data, direct, None)
        else:
            doc, data, previous = resume(direct, p, 2)
            if previous["status"] == "partial":
                advance(doc, data, direct, None)
        if not dual.exists():
            save([certificate(p, 2, m, k) for k in (False, True)], dual)
    ans = check(load(direct), p, 2, complete=True)
    d, e = ans["optimal_squared"]
    l, u = r["direct_A"]
    need(l <= e and d <= u, "power-basis control disagrees")
    a, b = load(dual)
    x, _, _ = verify_lp(p, 2, m, False, a)
    y, _, _ = verify_lp(p, 2, m, True, b)
    need(x[0] == x[1] == r["word_A"], "linear-program amplitude")
    need(y[0] <= r["word_W"][1] and r["word_W"][0] <= y[1], "weighted price")
    return ans["status"]


def run(folder, build=False, regenerate=False):
    if build:
        folder.mkdir(exist_ok=True)
        (folder/"controls").mkdir(exist_ok=True)
    rows = []
    for name, src in CASES.items():
        target, proof = folder/(name+".json"), folder/(name+".proof.json")
        if build:
            from quartic import make, optimize
            if not target.exists():
                with target.open("x", encoding="utf8") as f:
                    f.write(json.dumps(src)+"\n")
            need(parse(read(target)) == parse(src), "changed input")
            make(src, proof, 64, resume=True)
            if regenerate:
                need(read(proof) == optimize(src, 64), "changed optimizer result")
        actual = read(target)
        need(parse(actual) == parse(src), "benchmark inputs disagree")
        doc = read(proof)
        r = verify(actual, doc, 64)
        which = controls(src, folder/"controls"/name, r, build) if src[0] <= 6 else "none"
        row = {"case": name, "order": r["order"], "degree": r["degree"],
               "mode": doc["mode"], "power_control": which, "bytes": proof.stat().st_size}
        for tag in ("direct_A", "direct_W", "word_W"):
            interval(row, tag, r[tag])
        row["word_A"] = str(r["word_A"])
        for tag in ("direct_depth", "word_depth", "direct_trials", "word_trials",
                    "direct_copies", "word_copies", "direct_queries", "word_expected_queries"):
            row[tag] = str(r[tag])
        print(name, "direct", decimal(r["direct_A"][1]), "words", row["word_A"],
              "control", which, flush=True)
        rows.append(row)
    out = io.StringIO()
    writer = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    path = folder/"certified.csv"
    if build and not path.exists():
        with path.open("xb") as f:
            f.write(out.getvalue().encode())
    need(path.read_bytes() == out.getvalue().encode(), "stale table")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    need(not args.regenerate or args.build, "--regenerate requires --build")
    run(args.folder, args.build, args.regenerate)
