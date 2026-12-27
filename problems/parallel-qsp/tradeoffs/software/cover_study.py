"""Replay incremental set-partition certificates, including exact ties."""
import argparse
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
import json
import check
from check import load, insist
from poly import T, to_cheb, power
from instances import complex_filter, entropy, thermal
from report import decimal, as_csv, BASE
import cover_check

HOME = BASE.parent/"covers"


def cases():
    for i in range(2, 17):
        yield f"cheb-{i}-3"
    yield "cheb-24-3"
    yield from ("cheb-6-4", "cheb-8-4", "comb-3-3", "comb-8-3", "comb-12-3",
                "ent-8-3", "ent-12-3", "therm-8-3")


def spec(name):
    kind, k, q = name.split("-")
    k, q = int(k), int(q)
    p = {"cheb": lambda d: power(T(d), 2), "comb": complex_filter, "ent": entropy,
         "therm": lambda d: thermal(d, 4)}[kind](k*q)
    return dict(k=k, q=q, coefficients=to_cheb(p), basis="chebyshev", error="1/100")


def compare_composition(proof, k, q):
    # The first k roots in increasing order, mapped by T_q, cover all
    # levels of T_k. Markov gives the q^2 interval error on [-1,1].
    direct = proof["direct"]
    pts = check.root_list(check.polynomial(direct["polynomial"]), direct["roots"])
    labels = cover_check.composed(direct, pts, q)
    insist(labels is not None, "Chebyshev structure")
    actual = direct["bins"][direct["choice"]]
    same = all(len(row) == q and len({labels[i] for i in row}) == 1 for row in actual)
    lo = hi = Q(4**(k-1))
    for x, y, r in pts[:k]:
        insist(y == 0 and abs(x) <= 1, "real root center")
        value = abs(check.cheb(q, x))
        lo *= (1+max(0, value-q*q*r))**2
        hi *= (1+value+q*q*r)**2
    return lo, hi, same


def row(name, inp, proof):
    insist(inp == json.loads(json.dumps(spec(name), default=str)), "changed instance")
    result = cover_check.verify(inp, proof)
    insist(result["response"] == "target", "expected exact response")
    k, q = inp["k"], inp["q"]
    lo, hi = result["lower"], result["upper"]
    start = result["start_lower"], result["start_upper"]
    d0 = d1 = None
    same = ""
    if name.startswith("cheb"):
        u, v, same = compare_composition(proof, k, q)
        d0, d1 = lo/v, hi/u
        if same:
            insist(d0 <= 1 <= d1, "composition scale")
        elif d1 >= 1:
            same = "unresolved"  # a different optimal grouping could tie
    insist(result["optimal"], "this study requires optimality")
    return dict(case=name, k=k, q=q,
                partitions=factorial(k*q)//factorial(k)//factorial(q)**k,
                tuples=result["tuples"], remaining=result["survivors"],
                pair_nodes=result["branch_nodes"], nodes=result["visits"],
                optimal=result["optimal"], composition_selected=same,
                ratio_squared=decimal(result["ratio_squared"], 16),
                price_bound=decimal(result["dual"], lower=True),
                lower=decimal(lo, lower=True), upper=decimal(hi),
                start_lower=decimal(start[0], lower=True), start_upper=decimal(start[1]),
                over_start_lo=decimal(lo/start[1], lower=True),
                over_start_hi=decimal(hi/start[0]),
                over_composition_lo=decimal(d0, lower=True),
                over_composition_hi=decimal(d1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=HOME)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--case", action="append", choices=list(cases()))
    args = parser.parse_args()
    insist(not args.case or not args.write, "table requires a full grid")
    rows = []
    for name in args.case or cases():
        out = args.root/name
        a, b = out/"input.json", out/"proof.json"
        if args.generate:
            from run import generate
            from cover import solve
            from poly import save
            out.mkdir(parents=True, exist_ok=True)
            if not a.exists():
                save(a, spec(name))
            target = load(a)
            insist(target == json.loads(json.dumps(spec(name), default=str)), "resume input")
            if not b.exists():
                start = {"cheb-8-3": "width-8-3", "cheb-6-4": "width-6-4",
                         "cheb-8-4": "wave-8-4", "comb-3-3": "complex-3-3"}.get(name)
                old = load(BASE/start/"exact.json") if start else generate(target)
                candidate = solve(target, old, seconds=30., budget=4000)
                if not cover_check.verify(target, candidate)["optimal"]:
                    from cover_refine import strengthen
                    candidate = strengthen(target, candidate)
                insist(cover_check.verify(target, candidate)["optimal"], "prove exact winner")
                save(b, candidate)
        record = row(name, load(a), load(b))
        rows.append(record)
        print(name, "exact", record["optimal"], "ratio", record["ratio_squared"],
              "nodes", record["nodes"], "composition", record["over_composition_hi"],
              flush=True)
    if args.case:
        return
    table = as_csv(rows)
    f = args.root/"costs.csv"
    if args.write:
        f.write_text(table)
    insist(f.read_bytes() == table.encode(), "certificate table drift")


if __name__ == "__main__":
    main()
