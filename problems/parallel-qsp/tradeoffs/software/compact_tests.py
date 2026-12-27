"""Regression and negative controls for rounded norm enclosures."""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
import json

from angles import balance
from check import enclosure, evaluate, insist, load, verify
from compact import witness
from negative import reject
from poly import norm


ROOT = Path(__file__).resolve().parents[1]


def round_trips():
    rng = Random(19043)
    modes = set()
    count = 0
    for n in range(1, 12):
        for scale in (-219, 0, 237):
            p = [Q(2)**scale*Q(rng.randint(-40, 40), rng.choice((1, 3, 5, 7)))
                 for _ in range(n)]
            p[-1] = p[-1] or Q(2)**scale
            cert = witness(p, 18)
            low, high = enclosure(p, cert)
            l, h, *_ = norm(p, 23)
            insist(0 < low <= h and l <= high <= low*(1+Q(1, 2**17)),
                   "rounded bound inconsistent")
            insist(max(abs(evaluate(p, Q(i, 11))) for i in range(-11, 12)) <= high,
                   "missed a probe")
            modes.add(cert[1]["hull"] == "cosine")
            count += 1
    insist(len(modes) == 2, "missed a hull type")
    # The integer polynomial can be zero while the remainder is nonzero.
    p = [Q(1, 16), Q(1, 32)]
    lo, hi = enclosure(p, [1, dict(shift=0, hull="cosine")])
    insist(lo == 0 and hi == Q(3, 32), "positive discarded fraction")
    p = [-p[0], p[1]]
    for b, hull in product((-11, -2, 4), ("0", "cosine")):
        lo, hi = enclosure(p, [-1, dict(shift=b, hull=hull)])
        insist(lo <= Q(3, 32) <= hi, "negative floor or scaling")
    for shift in (True, 131073, -131073):
        reject(lambda: enclosure(p, [0, dict(shift=shift, hull="0")]), "compact shift")
    reject(lambda: enclosure(p, [0, dict(shift=0, hull={})]), "invalid compact")
    reject(lambda: enclosure(p, [2, dict(shift=0, hull="cosine")]), "invalid norm")
    reject(lambda: enclosure(p, [0, dict(shift=1, hull="1")]), "missing child")
    return count


def study(history=False):
    for q in (4, 16, 64):
        case = ROOT/"angular"/f"sine-{q}"
        inp = load(case/"input.json")
        c = [0]*(4*q+1)
        c[0], c[2*q], c[4*q] = "3/8", "-1/2", "1/8"
        insist(inp == dict(k=2, q=q, basis="chebyshev", coefficients=c), "sine input")
        cert = load(case/"compact.json")
        report = verify(inp, cert)
        insist(report["choice"] == "angles" and report["bias"] == 0,
               "lost the exact angle proposal")
        for key, price in [("angles", 16), ("angle-stride", 16*q**4)]:
            low, high = report["alternatives"][key]
            insist(low <= price <= high < low*(1+Q(1, 10**6)), "sine cost")
        if history:
            trial = json.loads(json.dumps(balance(inp, compact=True), default=str))
            insist(cert == trial, "changed compact proposal")
        if q == 64:
            insist(report["implemented"] < 16+Q(1, 10**7) and
                   report["rounding"] <= Q(1, 1 << 44), "large filter price")
            continue
        ordinary = verify(inp, load(case/"proof.json"))
        insist(ordinary["amplitude"][0] <= report["amplitude"][1] and
               report["amplitude"][0] <= ordinary["amplitude"][1], "price mismatch")
        bad = deepcopy(cert)
        bad["compiled"]["factors"][0]["real"][0] = "3"
        reject(lambda: verify(inp, bad), "overflows")
        bad = deepcopy(cert)
        bad["compiled"]["factors"][0]["real"][0] = str(Q(1, 3*(1 << 120)))
        reject(lambda: verify(inp, bad), "non-dyadic")
    for name in ("wave-2-4", "complex-2-4", "slack-2-5"):
        case = ROOT/"results"/name
        inp, old = load(case/"input.json"), load(case/"exact.json")
        proof = balance(inp, old, compact=True)
        initial = verify(inp, old)
        after = verify(inp, proof)
        insist(after["amplitude"][1] <= initial["amplitude"][1], "compact restart")
        if history:
            fresh = verify(inp, balance(inp, compact=True))
            insist(fresh["bias"] == 0 and fresh["rounding"] <= Q(1, 1 << 44),
                   "compact implementation")
    print("Compact certificates for three analytic optima and three restarts passed")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--history", action="store_true")
    opt = ap.parse_args()
    print("Compared", round_trips(), "rational polynomials with direct subdivision")
    study(opt.history)
