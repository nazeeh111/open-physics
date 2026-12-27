"""Stress tests for budget, gate, outcome, confidence and histogram linkage."""
from copy import deepcopy
from fractions import Fraction as Q
import json
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

import check
from check import insist, load
import menus
import plan_check as pc
import sign_only

HERE = Path(__file__).resolve().parent
BASE = HERE.parent


def reject(f, why):
    try:
        f()
    except ValueError as e:
        insist(why in str(e), "unexpected rejection "+str(e))
        return
    raise ValueError("incorrect acceptance: "+why)


def law_example():
    # On a maximally mixed qubit the success probability of each coin is 1/4.
    # The sign mean is 1/2, and the unnormalized signed success mean is 1/32.
    g = dict(start=[1, 0], rays=[[1, 1], [1, 1]])
    trial = dict(certificate={"kind": "product"}, walk=dict(gates=[g, g]))
    data = dict(k=2, q=1, coefficients=[0,0,0,0,1])
    law = menus.signed_law(data, trial, [Q(1,2)]*2)
    insist(law == [[[Q(15,64), Q(45,64)], [Q(1,64), Q(3,64)]]],
           "physical joint bit and sign law")


def cli_readout(path, menu, hist):
    def invoke():
        return subprocess.run([sys.executable, "-BO", str(HERE/"plan_check.py"), str(path),
                               str(menu), "--histogram", str(hist)], capture_output=True, text=True)
    r = invoke()
    insist(r.returncode == 0, r.stderr[-450:])
    report = json.loads(r.stdout)
    lower, upper = map(Q, report["estimate_enclosure"])
    insist(0 <= upper-lower <= Q(1, 1 << 96) and Q(219,100000) < lower < Q(221,100000),
           "rational readout enclosure")
    h = load(hist)
    h["program"] = "wrong"
    hist.write_text(json.dumps(h))
    r = invoke()
    insist(r.returncode and "another program" in r.stderr, "histogram must be tied to gates")


def large_readout():
    # A real 200-row instrument representing x^4 exactly. The tiny
    # constant perturbations cancel in pairs. The rational correction
    # creates denominators longer than CPython's default decimal cap.
    from random import Random
    import bisect
    from itertools import accumulate
    import math
    inp = dict(k=2, q=1, coefficients=[0,0,0,0,1])
    lines = [dict(local=None, odd=0, trials=2,
                  table=[str(Q(sign*j, 200*(1 << 80))), 0, "1/200"])
             for j in range(1, 101) for sign in (-1, 1)]
    gate = dict(start=[1, 0], rays=[[1, 1], [1, 1]])
    payload = dict(certificate=dict(kind="effects", rows=lines, bound=1),
                   walk=dict(gates=[gate]*200))
    program = dict(format="pqsp-program-1", candidates=dict(effects=payload))
    selected, reports = pc.verify(inp, program)
    budget = reports[selected]
    law = menus.test_law(inp, payload, budget, [Q(2,3), Q(1,3)])
    probabilities = [p for row in law for pair in row for p in pair]
    den = math.lcm(*(p.denominator for p in probabilities))
    cumul = list(accumulate(int(den*p) for p in probabilities))
    rng = Random(123)
    counts = [0]*len(cumul)
    for _ in range(budget["shots"]):
        counts[bisect.bisect_right(cumul, rng.randrange(den))] += 1
    nums = iter(counts)
    rows = [[[next(nums), next(nums)] for _ in row] for row in law]
    value = pc.readout(payload, budget, rows)
    insist(value.denominator > 10**4300 and budget["shots"] == 11805, "long readout")
    hist = dict(method="effects", program=pc.fingerprint(payload), rows=rows)
    with TemporaryDirectory() as d:
        paths = [Path(d)/f"{i}.json" for i in range(3)]
        for p, obj in zip(paths, (inp, program, hist)):
            p.write_text(json.dumps(obj))
        output = subprocess.check_output([sys.executable, "-BO", str(HERE/"plan_check.py"),
                                          *paths[:2], "--histogram", paths[2]], text=True)
    lo, hi = map(Q, json.loads(output)["estimate_enclosure"])
    insist(lo <= value <= hi and hi-lo <= Q(1, 1 << 96), "long estimate serialized")


def main():
    law_example()
    large_readout()
    for n in (2, 5, 9, 40, 1000, 10**12):
        b = pc.log_upper(Q(n))
        # exp is strictly increasing. A positive partial sum is a lower bound.
        below = Q(int(b*(1 << 120)), 1 << 120)
        # Use the original upper rational if the margin was rounded away.
        if sum(below**i/factorial(i) for i in range(144)) <= n:
            insist(sum(b**i/factorial(i) for i in range(144)) > n, "log upper regression")
    insist(pc.log_upper(1) == 0, "log 1")
    edge = BASE/"results"/"edge-2-4"/"input.json"
    inp = load(edge)
    options = menus.menu("edge-2-4", load(BASE/"planning"/"edge-2-4.json"))
    name, info = pc.verify(inp, options, expect=["effects","exact","carrier"])
    insist(name == "effects" and info["exact"]["shots"] == 302535
           and info["effects"]["shots"] == 11852, "edge budgets")
    reject(lambda: pc.verify(inp, options, expect=["mesh"]), "missing candidate")
    cut = dict(format=options["format"], candidates={"exact": options["candidates"]["exact"]})
    insist(pc.verify(inp, cut, Q(1,10**14))[0] is None, "insufficient error allowance")
    reject(lambda: pc.verify(inp, cut, tail=Q(1,30)), "assumptions")
    for weights in ([0,1], [1], [True,1]):
        wrong = deepcopy(cut)
        wrong["candidates"]["exact"]["dual"]["weights"] = weights
        reject(lambda: pc.verify(inp, wrong), "nonrational" if weights[0] is True else "weights")
    wrong = deepcopy(cut)
    wrong["candidates"]["exact"]["dual"]["norm"][1] += "0"
    reject(lambda: pc.verify(inp, wrong), "split code")
    raw = load(BASE/"planning"/"histogram.json")
    h = deepcopy(raw["rows"])
    h[0][0][0] += 1
    reject(lambda: pc.readout(options["candidates"][name], info[name], h), "shot count")
    h[0][0][0] = -1
    reject(lambda: pc.readout(options["candidates"][name], info[name], h), "bad integer")
    hard = Q(-7, 10**5500+1)
    bound = pc.estimate_bounds(hard, Q(1,40))
    json.dumps(bound, default=str)
    lo, hi = bound["estimate_enclosure"]
    insist(lo <= hard <= hi and hi-lo <= Q(1, 1 << 96), "outward serialization")
    mass = load(BASE/"statistics"/"edge-8-1.json")
    reject(lambda: sign_only.interval(dict(mass, k=1)), "bad integer")
    reject(lambda: sign_only.interval(dict(mass, failure=1)), "failure")
    reject(lambda: sign_only.interval(dict(mass, mass={"rounds":10, "positive_signs":11})),
           "positive signs")
    for k in (2, 4, 16):
        for j in range(5):
            x = Q(j,4)
            n = 1 << (2*k+1)
            p = x**k+(1-x)**k
            m = dict(rounds=n, positive_signs=int(n*(1+p)/2))
            # The top trace alone is enough when the response is constant.
            x0, x1 = sign_only.interval(dict(k=k,q=1,chebyshev=[[0,1]],
                                              mass=m,failure="1/20"))
            insist(x0 <= p <= x1, "power trace enclosure")
    with TemporaryDirectory() as folder:
        menu, hist = Path(folder)/"m.json", Path(folder)/"h.json"
        # The output of the CLI is also checked for a single-method plan.
        offer = dict(format=options["format"], candidates={name:options["candidates"][name]})
        menu.write_text(json.dumps(offer))
        hist.write_text(json.dumps(raw))
        cli_readout(edge, menu, hist)
    print("Signed probabilities, schedule errors, score serialization and histogram tests passed")


if __name__ == "__main__":
    main()
