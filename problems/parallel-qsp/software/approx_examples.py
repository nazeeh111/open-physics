#!/usr/bin/env python3
"""Build or replay the two approximation methods on small and repeated-root inputs."""
import argparse
from fractions import Fraction as Q
from pathlib import Path

from cases import transform
from endpoint import solve
from endpoint_check import inspect_endpoint, polynomial
from solve import save
from sweep import approximate
from sweep_check import audit
from verify import check, read, require

DATA = Path(__file__).resolve().parents[1]/"results"

CASES = [("cheb", 4, 3, 0), ("amplify", 6, 2, 0),
         ("power", 16, 2, 0), ("moment", 11, 2, 1), ("entropy", 12, 2, 0)]


def compare(case, out, write):
    name = "-".join(map(str, case))+".json"
    record = read(DATA/name)
    root = out/name
    if write and not root.exists():
        proof = approximate(record, "1/4")
        audit(record, proof, transform(*case), case[2], "1/4")
        save(proof, root)
    proof = read(root)
    result = audit(record, proof, transform(*case), case[2], "1/4")
    exact = check(record, transform(*case), case[2], complete=True)
    require(exact["winner_proved"], "reference allocation not verified")
    a, b = exact["optimal_squared"]
    lo, hi = result["bounds"]
    u, v = result["achieved"]
    require(lo <= b and a <= hi and v <= (1+Q(1, 2**32))*a and hi <= Q(5, 4)*lo, "inconsistent comparison")
    print(name, "states", result["states"], "probes", result["probes"],
          "upper bound on squared cost ratio (rounded)", f"{float(v/a):.12g}", flush=True)


def endpoints(out, write):
    # D=94. Every full bin has an odd sum of odd exponents. A split with
    # exponents +1,-1 exists by separating one pair and grouping the rest.
    q = Q(129, 128)
    a = [q**j for j in (1, 3, 5) for _ in range(16 if j < 5 else 15)]
    r = a+[1/x for x in a]
    if write and not (out/"ratio-proof.json").exists():
        save(list(map(str, r)), out/"ratios.json")
        save(list(map(str, polynomial(r))), out/"ratio-polynomial.json")
        save(solve(r, 2, "1/100"), out/"ratio-proof.json")
    require(read(out/"ratios.json") == list(map(str, r)), "changed example")
    proof = read(out/"ratio-proof.json")
    lo, hi = inspect_endpoint(r, 2, proof, "1/100", read(out/"ratio-polynomial.json"))
    require(lo <= q == hi, "known optimum not returned")
    print("Degree 188, two threads, epsilon 0.01, returned K^2", hi, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", nargs="?", type=Path, default=DATA.parent/"approximations")
    parser.add_argument("--write", action="store_true", help="produce missing proofs")
    args = parser.parse_args()
    if args.write:
        require(args.out.resolve() != DATA.resolve(), "use a separate output directory")
        args.out.mkdir(parents=True, exist_ok=True)
    for case in CASES:
        compare(case, args.out, args.write)
    endpoints(args.out, args.write)


if __name__ == "__main__":
    main()
