"""Check the angle rule against the saved partitions and exact small optima."""
import argparse
import json
from math import prod
from pathlib import Path

import check
from check import insist, load, target, polynomial, root_list, individual
from angle_check import audit
from report import BASE, as_csv, decimal
from instances import cases

ROOT = BASE.parent/"angular"


def propose(k, points):
    from angles import angle_proxies, proposals
    from direct import block
    data = angle_proxies(points, k)
    rows = proposals(data, k, len(points))["angles"]
    return dict(data=data, rows=rows, witnesses=[block(points, row, 24)[2] for row in rows])


def verify(name, variant, inp, baseline, points, s, record):
    k = inp["k"]
    rows = record["rows"]
    insist(len(record["witnesses"]) == len(rows) == k, "missing witness")
    insist(sorted(check.nat(i) for row in rows for i in row) == list(range(len(points))),
           "invalid root allocation")
    spans = audit(points, k, rows, record["data"])
    bounds = [individual(points, row, wit) for row, wit in zip(rows, record["witnesses"])]
    lo = max(baseline["response_norm"][0], s[-1]*prod(b[0] for b in bounds))
    hi = s[-1]*prod(b[1] for b in bounds)
    insist(0 < lo <= hi, "invalid angle interval")
    out = dict(case=name, variant=variant, k=k, q=inp["q"], objects=len(points),
               angle_lo=decimal(lo, lower=True), angle_hi=decimal(hi),
               baseline_hi=decimal(baseline["amplitude"][1]),
               optimum=baseline.get("optimal", False), span_hi=decimal(spans["angle_width"]),
               displacement_hi=decimal(spans["angle_displacement"]))
    for method in ("stride", "snake", "moment", "cheng"):
        if method in baseline["alternatives"]:
            a, b = baseline["alternatives"][method]
            out[method+"_lo"] = decimal(a, lower=True)
            out[method+"_hi"] = decimal(b)
            out["vs_"+method] = "smaller" if hi < a else "larger" if b < lo else "overlap"
    if out["optimum"]:
        insist(hi >= baseline["amplitude"][0], "smaller than optimal")
        out["ratio_hi"] = decimal(hi/baseline["amplitude"][0])
    return out


def check_baselines(k, points, bins):
    """Reconstruct the two conventional orders from the verified disk centers."""
    from cmath import phase
    from assign import disk, rounded
    by_x = sorted(range(len(points)), key=points.__getitem__)
    stride = sorted(sorted(by_x[j::k]) for j in range(k))
    insist(stride == bins["stride"], "stride baseline relabeled")
    order = sorted((phase(w), abs(w), i)
                   for i, pt in enumerate(points) for w in [disk(pt)])
    # Complete rows run in opposite directions. The last can be partial.
    snake = [[] for _ in range(k)]
    for start in range(0, len(order), k):
        row = snake[::-1] if (start//k) % 2 else snake
        for group, (_, _, i) in zip(row, order[start:start+k]):
            group.append(i)
    insist(sorted(sorted(g) for g in snake) == bins["snake"], "snake baseline relabeled")
    n = len(points)
    counts = [n//k+int(i < n % k) for i in range(k)]
    moment = rounded([disk(pt) for pt in points], list(range(n)), counts)
    insist(sorted(sorted(g) for g in moment) == bins["moment"], "moment baseline relabeled")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=ROOT)
    ap.add_argument("--results", type=Path, default=BASE,
                    help="input directory with the baseline responses and certificates")
    ap.add_argument("--generate", action="store_true")
    ap.add_argument("--history", action="store_true")
    args = ap.parse_args()
    if args.generate:
        args.root.mkdir(parents=True, exist_ok=True)
    rows = []
    for name, (data, methods, _, _) in cases().items():
        for variant in methods:
            if variant not in {"exact", "carrier", "mesh"}:
                continue
            base = args.results/name
            inp = load(base/"input.json")
            insist(inp == json.loads(json.dumps(data, default=str)), "input mismatch")
            proof = load(base/(variant+".json"))
            insist(proof["kind"] == "product" and proof["variant"] == variant, "wrong variant")
            baseline = check.verify(inp, proof)
            k, q, _ = target(inp)
            s = polynomial(proof["polynomial"], 2*k*q)
            pts = root_list(s, proof["roots"])
            check_baselines(k, pts, proof["bins"])
            path = args.root/f"grid-{name}-{variant}.json"
            if args.generate and not path.exists():
                from poly import save
                trial = propose(k, pts)
                verify(name, variant, inp, baseline, pts, s, trial)
                save(path, trial)
            record = load(path)
            if args.history:
                insist(json.loads(json.dumps(propose(k, pts), default=str)) == record,
                       "proposal changed")
            rows.append(verify(name, variant, inp, baseline, pts, s, record))
            print(name, variant, rows[-1]["angle_hi"], flush=True)
    out = args.root/"grid.csv"
    table = as_csv(rows).encode()
    if args.generate and not out.exists():
        out.write_bytes(table)
    insist(out.read_bytes() == table, "angle table differs")
    print("Angle partitions", len(rows), "certified optima", sum(r["optimum"] for r in rows))


if __name__ == "__main__":
    main()
