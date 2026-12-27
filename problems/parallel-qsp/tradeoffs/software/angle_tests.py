"""Check two analytic optima, restart behavior, and bad angle claims."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json

from angles import balance
from check import load, verify, insist
from negative import reject

ROOT = Path(__file__).resolve().parents[1]


def check_peak_restart():
    """A shared exact peak beats the looser upper bound from separate disks."""
    from poly import product, power, norm
    from direct import block, partitions, key, compile_factors
    from check import root_list
    factors = [[1, 16], [-1, 4], [-1, 2], [-3, 4]]
    polynomial = power(product(factors), 2)
    inp = dict(k=2, q=2, coefficients=polynomial)
    layers = [dict(f=f, multiplicity=2, precision=10,
                   upper=[[-f[0]*1024//f[1], 0, int(i == 3)]])
              for i, f in enumerate(factors)]
    pts = root_list(polynomial, layers)
    groups = [[0, 3], [1, 2]]
    norms = {key(g): block(pts, g, 24)[2] for p in partitions(4, 2, 2) for g in p}
    witness = norm(polynomial, 24)[2:]
    proof = dict(kind="product", variant="exact", polynomial=polynomial,
                 bins=dict(initial=groups), choice="initial", norms=norms, roots=layers,
                 bias=[0, "0"], target_norm=witness, response_norm=witness,
                 exhaustive=True, compiled=compile_factors(polynomial, pts, groups))
    before = verify(inp, proof)
    insist(before["common_maximum"] == -1, "failed to detect common peak")
    extended = balance(inp, proof)
    after = verify(inp, extended)
    insist(after["amplitude"] == before["amplitude"] and after["choice"] == "initial",
           "lost common maximum on resume")
    loose = dict(extended, exhaustive=False)
    reject(lambda: verify(inp, loose), "inferior certified selection")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--history", action="store_true")
    opts = ap.parse_args()
    check_peak_restart()
    for q in (4, 16):
        case = ROOT/"angular"/f"sine-{q}"
        inp, cert = load(case/"input.json"), load(case/"proof.json")
        c = [0]*(4*q+1)
        c[0], c[2*q], c[4*q] = "3/8", "-1/2", "1/8"
        insist(inp == dict(k=2, q=q, basis="chebyshev", coefficients=c),
               "expected (1-T_q²)^2")
        report = verify(inp, cert)
        for name, cost in (("angles", 4), ("angle-stride", 4*q*q)):
            low, high = report["alternatives"][name]
            insist(low <= cost**2 <= high < low*(1+Q(1, 10**5)), "two-thread cost")
        insist(cert["choice"] == "angles" and report["angle_log_cost"] < 11,
               "angle selection or spacing")
        if opts.history:
            insist(json.loads(json.dumps(balance(inp), default=str)) == cert,
                   "regenerating the sine example")
        if q == 4:
            changed = deepcopy(cert)
            changed["angle_balance"]["angles"] = [0]*(2*q-1)
            reject(lambda: verify(inp, changed), "angle")
            changed = deepcopy(cert)
            changed["bins"]["angles"] = cert["bins"]["angle-stride"]
            changed["choice"] = "angle-stride"
            reject(lambda: verify(inp, changed), "angle allocation")
            changed = deepcopy(cert)
            changed["bins"]["angle-stride"] = cert["bins"]["angles"]
            reject(lambda: verify(inp, changed), "angle stride")
            insist(balance(inp, cert) == cert, "changed a verified restart")
    for name in ["wave-2-4", "slack-2-5", "complex-2-4", "edge-2-4"]:
        folder = ROOT/"results"/name
        inp, old = load(folder/"input.json"), load(folder/"exact.json")
        old_value = verify(inp, old)["amplitude"][1]
        if name == "wave-2-4":
            from angle_study import check_baselines
            from check import root_list, target
            k, _, polynomial = target(inp)
            points = root_list(polynomial, old["roots"])
            bins = old["bins"]
            check_baselines(k, points, bins)
            for key, other in (("stride", "snake"), ("snake", "stride"), ("moment", "snake")):
                relabeled = dict(bins, **{key: bins[other]})
                reject(lambda: check_baselines(k, points, relabeled), key+" baseline")
        kept = deepcopy(old)
        extension = balance(inp, old)
        result = verify(inp, extension)
        insist(old == kept and "angle_log_cost" in result, "checkpoint or extension changed")
        insist(result["amplitude"][1] <= old_value, "higher verified scale on resume")
        insist(balance(inp, extension) == extension, "second restart changed result")
    print("Two exact cost comparisons, five restarts and seven negative controls passed")


if __name__ == "__main__":
    main()
