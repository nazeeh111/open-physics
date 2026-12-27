"""Replay numerical baseline labels, separate from the arithmetic proof.

Generation uses the original NumPy ordering for Cheng's adapter, which
depends on the numerical environment. In all cases the cost calculation
uses the recorded algebraic root objects and rational norm enclosures.
"""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path

from angle_study import check_baselines
from check import load, insist, polynomial, root_list, target
from compare import cheng
from instances import cases
from negative import reject
from report import BASE


def check_cheng(k, s, pts, proof):
    status, assignment = cheng(s, pts, k)
    insist(status == proof["cheng"] and assignment == proof["bins"].get("cheng"),
           "Cheng status or partition changed")
    return status


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--results", type=Path, default=BASE)
    args = ap.parse_args()
    status = Counter()
    for name, (data, methods, _, _) in cases().items():
        folder = args.results/name
        inp = load(folder/"input.json")
        insist(inp == json.loads(json.dumps(data, default=str)), "input mismatch")
        k, q, _ = target(inp)
        for method in methods:
            if method not in ("exact", "mesh", "carrier"):
                continue
            proof = load(folder/(method+".json"))
            insist(proof["kind"] == "product" and proof["variant"] == method, "variant")
            s = polynomial(proof["polynomial"], 2*k*q)
            pts = root_list(s, proof["roots"])
            check_baselines(k, pts, proof["bins"])
            status[check_cheng(k, s, pts, proof)] += 1
            if (name, method) == ("wave-2-4", "exact"):
                bad = deepcopy(proof)
                bad["bins"]["cheng"] = proof["bins"]["snake"]
                reject(lambda: check_cheng(k, s, pts, bad), "Cheng status")
    insist(sum(status.values()) == 53, "incomplete baseline grid")
    print("Reconstructed baseline labels for 53 responses", dict(sorted(status.items())))


if __name__ == "__main__":
    main()
