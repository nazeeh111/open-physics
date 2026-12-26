#!/usr/bin/env python3
"""Directed comparisons after replaying reserve_batch.py and controls.py."""
import csv
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

from verify import require


def read_rows(p):
    with p.open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))


def upward_sqrt(q, places=8):
    m = 10**places
    n = isqrt(q.numerator*m*m // q.denominator)
    n += (Q(n*n, m*m) < q)
    return f"{n//m}.{n%m:0{places}d}"


def evaluate(path):
    a, b = (read_rows(path/name) for name in ("comparison.csv", "controls.csv"))
    require(len(a) == len(b) == len({r["case"] for r in a}) == 30, "unexpected rows")
    for u, v in zip(a, b):
        require((u["case"], u["cohort"]) == (v["case"], v["cohort"]), "misaligned")
        u.update(v)
    methods = (("pool_K2",), ("exchange2",), ("matched2_K2",), ("matched3_K2",),
               ("matched3_K2", "pool_K2"), ("reserved_K2",), ("single_K2",), ("depth2_K2",), ("final2",),
               ("final2", "matched3_K2"), ("final2", "matched3_K2", "pool_K2"))
    for cohort, count in (("development", 16), ("held-out", 14)):
        rows = [r for r in a if r["cohort"] == cohort]
        require(len(rows) == count, "cohort size")
        for method in methods:
            ratio = [min(Q(r[k+"_hi"]) for k in method)/Q(r["opt2_lo"]) for r in rows]
            n = sum(u <= Q("1.00000001") for u in ratio)
            print(cohort, "+".join(method), n, "/", count, upward_sqrt(max(ratio)))
        for r in rows:
            for i, j in (("final2", "matched3_K2"), ("matched3_K2", "final2")):
                if Q(r[i+"_hi"]) < Q(r[j+"_lo"]):
                    print("strict:", i, r["case"])
            if Q(r["final2_hi"]) < min(Q(r[k+"_lo"]) for k in ("matched3_K2", "pool_K2")):
                print("strict versus both:", r["case"])
        if cohort == "held-out":
            c = next(r for r in rows if r["case"] == "cos-22-2-7")
            lo, hi = Q(c["ratio2_lo"]), Q(c["ratio2_hi"])
            require(Q("1.02490")**2 < lo <= hi < Q("1.02491")**2, "cost ratio")
            require(Q("1.1034") < lo**2 <= hi**2 < Q("1.1035"), "fourth power")
    return a


if __name__ == "__main__":
    evaluate(Path(__file__).resolve().parent.parent/"reserves")
