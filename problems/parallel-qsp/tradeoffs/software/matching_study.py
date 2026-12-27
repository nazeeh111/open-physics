"""Regenerate or replay the extra quadratic-cap matching certificates."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations
from math import prod
import argparse
import json
from check import load, insist, root_list, polynomial
from report import decimal, as_csv
from instances import complex_filter, to_cheb, entropy
import pair_check

BASE = Path(__file__).resolve().parent.parent/"matching"


def cases():
    for k in [6, 8, 12, 24]:
        yield f"wave-{k}", dict(k=k, q=2, basis="chebyshev",
                                coefficients=["1/2"]+[0]*(4*k-1)+["1/2"])
    for name, k, s in [("complex-6", 6, complex_filter(12)), ("small-entropy", 3, entropy(6)),
                       ("zero-objects", 4, [1])]:
        yield name, dict(k=k, q=2, basis="chebyshev", coefficients=to_cheb(s))


def strict_optimum(certificate, hi):
    """For the six-by-six example prove optimality against every other assignment."""
    s = polynomial(certificate["polynomial"])
    pts = root_list(s, certificate["roots"])
    insist(len(pts) == 12 and all(y == 0 and abs(x) > r for x, y, r in pts), "real separated")
    a = [i for i, (x, _, _) in enumerate(pts) if x < 0]
    b = [i for i, (x, _, _) in enumerate(pts) if x > 0]
    insist(len(a) == len(b) == 6, "endpoint sides")
    costs = {}
    for i in a:
        for j in b:
            mid = (pts[i][0]+pts[j][0])/2
            insist(abs(mid) <= 1, "vertex in interval")
            costs[i, j] = max(pair_check.floor_at(pts[i], t)*pair_check.floor_at(pts[j], t)
                              for t in (-1, mid, 1))
    chosen = certificate["bins"][certificate["choice"]]
    others = [s[-1]*prod(costs[i, j] for i, j in zip(a, p)) for p in permutations(b)
              if sorted(sorted(pair) for pair in zip(a, p)) != chosen]
    insist(len(others) == 719 and min(others) > hi, "assignment optimality not separated")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=BASE)
    ap.add_argument("--generate", action="store_true")
    ap.add_argument("--write", action="store_true")
    arg = ap.parse_args()
    rows = []
    for name, formula in cases():
        directory = arg.root/name
        inp, proof = (directory/n for n in ("input.json", "proof.json"))
        if arg.generate:
            from poly import save
            from pairing import build
            directory.mkdir(exist_ok=True, parents=True)
            if not inp.exists():
                save(inp, formula)
        data = load(inp)
        insist(data == json.loads(json.dumps(formula, default=str)), "target mismatch")
        if arg.generate and not proof.exists():
            save(proof, build(data))
        c = load(proof)
        result = pair_check.verify(data, c)
        insist(result["ratio_squared"] <= 1+Q(1, 10**8), "ratio too loose")
        lo, hi = result["optimal_raw_squared"]
        if name == "wave-6":
            strict_optimum(c, hi)
        diag = result["alternatives"].get("diagonal") if name.startswith("wave") else None
        rows.append(dict(case=name, k=data["k"], raw_lower=decimal(lo, lower=True),
                         raw_upper=decimal(hi), ratio_squared=decimal(hi/lo, 18),
                         over_diagonal_squared_lo=decimal(lo/diag[1], lower=True) if diag else "",
                         over_diagonal_squared_hi=decimal(hi/diag[0]) if diag else ""))
        print(name, "relative squared loss <=", decimal(hi/lo-1, 18), flush=True)
    out = arg.root/"costs.csv"
    csv = as_csv(rows)
    if arg.write:
        out.write_text(csv)
    insist(csv.encode() == out.read_bytes(), "matching table differs")


if __name__ == "__main__":
    main()
