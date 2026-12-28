"""Regression tests for scale, bias, depth, reporting and root precision.

This test regenerates a small study in a temporary directory. Use --large
to verify all 226 complex roots of the high-precision stress polynomial.
"""
import argparse
from copy import deepcopy
import csv
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory

import bench
import check
from check import insist, load
from poly import save
import report
import roots
import walk
import pair_check
import pointer_check
from negative import reject

HERE = Path(__file__).resolve().parent.parent


def rescale(proof, n):
    compiled = proof["compiled"]
    f = compiled["factors"][0]
    for key in ("real", "imag"):
        f[key] = [Q(x)/n for x in f[key]]
    compiled["amplitude"] = Q(compiled["amplitude"])*n*n


def check_swap_constant():
    # The raw test in the relaxed pair bound, before proxy perturbations.
    u = Q(1, 2**20)
    points = [(a, b) for a in (-1, 1) for b in (u, 2+u)]
    def squared(i, j):
        return sum((x-y)**2 for x, y in zip(points[i], points[j]))
    ratios = [squared(i^1, j)*squared(i, j^1)/(squared(0, 1)*squared(2, 3))
              for i in (0, 1) for j in (2, 3)]
    insist(ratios == [4, 1, 1, 4], "relaxed swap multipliers squared")
    def norm2(x, start):
        (a, b), (c, d) = points[start:start+2]
        return ((x-a)**2+b**2)*((x-c)**2+d**2)
    rho2 = norm2(1, 0)*norm2(-1, 2)/(norm2(1, 2)*norm2(-1, 0))
    pair = (1+2*(1/u+1/(2+u)))**2
    insist(((2-Q(1, 100000))*pair)**2 < rho2 < (2*pair)**2,
           "factor two in relaxed pair estimate")


def check_assignment():
    # On (1-x^2)^12, two monochromatic bins are stuck at zero raw
    # determinant, even after any single swap. Distinct proxies let
    # the exchange loop reach K=1 by putting three of each type per bin.
    from improve import determinant_partition
    pts = [(Q(-1), Q(0), Q(0))]*6+[(Q(1), Q(0), Q(0))]*6
    bins, swaps = determinant_partition(pts, [list(range(6)),list(range(6,12))], 6)
    insist(swaps == 3 and sorted(i for row in bins for i in row) == list(range(12))
           and all(len(row) == 6 and sum(i<6 for i in row) == 3 for row in bins),
           "degenerate Vandermonde objective")
    coarse = list(pts)
    coarse[0] = (Q(-1), Q(0), Q(1,10))
    insist(determinant_partition(coarse,bins,6) is None, "coarse proxies")
    path = HERE/"matching/wave-6"
    data, proof = load(path/"input.json"), load(path/"proof.json")
    changed = dict(data, error="1/100",
                   coefficients=[Q(c)*Q(1001, 1000) for c in data["coefficients"]])
    altered = dict(proof, variant="carrier", bias=[1, "0"])
    reject(lambda: pair_check.verify(changed, altered), "exact target")
    exact = pair_check.verify(data, proof)
    rescale(proof, 2)
    modified = pair_check.verify(data, proof)
    insist(modified["optimal_raw_squared"] == exact["optimal_raw_squared"] and
           modified["implemented"] == 4*exact["implemented"] and
           modified["rounding"] == exact["rounding"], "compiled gain in dual report")
    proof["dual"]["prices"][0] = 1000
    reject(lambda: pair_check.verify(data, proof), "singleton")
    proof = load(path/"proof.json")
    proof["dual"]["probes"] = [0]*len(proof["dual"]["probes"])
    reject(lambda: pair_check.verify(data, proof), "pair cover")
    # T_2^2 = (1+T_4)/2, implementable as one letter of degree two.
    p = dict(k=2, q=1, basis="chebyshev", coefficients=["1/2", 0, 0, 0, "1/2"])
    c = dict(kind="appendix", depth=2, bound=1, terms=[[[2], 1]])
    status = check.verify(p, c)
    insist(status["word_depth"] == 2 and not status["within_requested_cap"], "depth")
    ptr = HERE/"pointer"
    bad = load(ptr/"proof.json")
    bad["bound"] = 0
    reject(lambda: pointer_check.verify(load(ptr/"input.json"), bad), "total pointer range")
    print("matching, depth and pointer regression tests passed", flush=True)


def check_range():
    with TemporaryDirectory() as root:
        root = Path(root)
        case = "edge-2-4"
        sample, methods, exact, _ = bench.cases()[case]
        for method in methods:
            bench.one(root, case, method, sample, exact, False)
        path = root/case
        inp = load(path/"input.json")
        for method in ("exact", "carrier", "effects"):
            filename = path/(method+".json")
            proof = load(filename)
            if method == "exact":
                # The decimal rescaling preserves the residual but can
                # introduce an odd denominator. Check the interface first.
                rescale(proof, 10)
                reject(lambda: check.verify(inp, proof), "non-dyadic")
                proof = load(filename)
                rescale(proof, 16)
                proof["bins"]["used"] = proof["bins"][proof["choice"]]
                save(filename, proof)
                mult = Q(proof["compiled"]["amplitude"])
            save(path/(method+".walk.json"), walk.program(inp, proof))
        rows = report.replay(root, [case])["costs.csv"]
        result = next(x for x in csv.DictReader(StringIO(rows)) if x["method"] == "exact")
        insist(Q(result["used_A_hi"]) >= mult > Q(result["proposal_used_A_hi"])*255,
               "reserved header replaced")
        print("mutated gain", result["used_A_hi"], "separate proposal",
              result["proposal_used_A_hi"], flush=True)


def check_near_real():
    """Protect the exact path against a real starting pair for a positive quadratic."""
    import plan
    import plan_check
    import run
    from poly import mul
    target = dict(k=2, q=1, basis="power", coefficients=["1.0000000000000001", -2, 1])
    proof = run.generate(target, exhaustive=True)
    with TemporaryDirectory() as folder:
        dest = Path(folder)/"notch.json"
        save(dest, proof)
        direct = check.verify(target, load(dest))
        insist(direct["normalized_sq"] == (1, 1), "single-root allocation")
        candidates = {m: plan.propose(target, m, False, None, 40)
                      for m in ("effects", "exact")}
        menu = dict(format="pqsp-program-1", candidates=candidates)
        save(dest, menu)
        winner, info = plan_check.verify(target, load(dest))
        insist(winner == "exact" and info["exact"]["shots"] == 47218 and
               info["effects"]["shots"] == 188871, "near-real menu")
    for places in (16, 36, 58, 80, 170):
        n = 10**places
        for factor in ([1], [1, 0, 1], [5, 4, 1]):
            coeffs = mul([n+1, -2*n, n], factor)
            layers = roots.isolate(coeffs, max(116, 2*places))
            pts = check.root_list(coeffs, layers)
            insist(len(pts) == len(coeffs)//2 and all(y > r for x, y, r in pts),
                   "unresolved conjugate pair")
    # A pair of real roots with odd multiplicity cannot define a global square.
    reject(lambda: roots.isolate([10**16-1, -2*10**16, 10**16]), "odd real multiplicity")
    print("Near-real root layers and both shot budgets verified", flush=True)


def test_roots(large):
    f = [1]+[0]*225+[1]
    insist(roots.refine(f, 1j, 128) == (0, 1 << 128), "binary scaling")
    if large:
        centers = roots.sample_layer(f, 128, "power")
        layer = dict(f=f, multiplicity=1, precision=128, upper=centers)
        pts = check.root_list([Q(x, 2) for x in f], [layer])
        insist(len(pts) == 113, "root count")
        print("226 roots of (1+x^226)/2 verified", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    options = parser.parse_args()
    check_swap_constant()
    check_assignment()
    check_range()
    check_near_real()
    test_roots(options.large)
    print("regressions passed")
