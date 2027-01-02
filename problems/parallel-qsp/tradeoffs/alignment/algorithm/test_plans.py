"""Regressions and independent cross-checks for the certified selection rule."""

import argparse
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile

from cases import CASES
from confirm import check, fraction_value as read_fraction, test_weights as weights_for_tests
from packet_io import encode, problem, read, require
from solve import solve

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def fraction_value(raw):
    return Q(1) if raw == "1" else read_fraction(raw)


def verify_small():
    path = ROOT/"small"
    sys.path.insert(0, str(path))
    try:
        from source import instance
        from compare import panel
    finally:
        sys.path.pop(0)
    header, *records = (path/"cases.txt").read_text(encoding="ascii").splitlines()
    col = header.split().index("K2_min")
    seen, methods = 0, Counter()
    dual = None
    for record, (index, k, q, roots, *_rest) in zip(records, panel(), strict=True):
        data = instance(k, q, roots)
        plan = solve(data)
        summary = check(data, plan)
        require(summary["optimal"] and fraction_value(summary["squared"]) ==
                Q(record.split()[col]), f"failed optimum {index}")
        methods[summary["method"]] += 1
        if plan["method"] == "residual":
            dual = data, plan
        seen += 1
    require(seen == 60 and dual is not None, "panel coverage")
    print("Exact reference matches", seen, sorted(methods.items()))
    return dual


def exhaustive(roots, loads):
    """Brute-force continuous prices from endpoint products on the inner region."""
    if not roots:
        return Q(1)
    price = None
    for row in combinations(range(len(roots)), loads[0]):
        part = [roots[j] for j in row]
        total = max(prod((x-a)**2+h for a, h in part) for x in [-1, 1])
        rest = [r for j, r in enumerate(roots) if j not in row]
        result = total*exhaustive(rest, loads[1:])
        price = min(price, result) if price is not None else result
    return price


def other_cases():
    rng = Random(147405)
    ncase = 0
    for n in range(4, 9):
        for k in range(2, min(4, n)+1):
            for _ in range(4):
                data = {"k": k, "quadratics": [
                    [str(Q(rng.randint(-7, 7), 21)), str(Q(rng.randrange(3), 20)), 1]
                    for _ in range(n)]}
                _, _, pts = problem(data)
                roots = [(a, h) for a, h, _ in pts]
                expect = exhaustive(roots, sorted(n//k+int(i < n % k) for i in range(k)))
                whole = max(prod((x-a)**2+h for a, h in roots) for x in [-1, 1])
                plan = solve(data)
                out = check(data, plan)
                require(out["optimal"] and fraction_value(out["squared"]) ==
                        expect/whole, "unequal-size optimum")
                ncase += 1
    print("Additional endpoint optima", ncase)


def reject(data, plan, tag):
    try:
        check(data, plan)
    except ValueError:
        return
    raise RuntimeError("accepted changed "+tag)


def controls(data, plan):
    # Start from a non-unit optimum so the dual records are consequential.
    require(plan["certificate"]["lower"], "missing residual")
    for field in ("input", "version", "method", "rows", "certificate"):
        bad = deepcopy(plan)
        del bad[field]
        reject(data, bad, field)
    for token in ("lower", "decimal", "order", "mask", "price", "copy"):
        bad = deepcopy(plan)
        proof = bad["certificate"]
        if token == "lower":
            proof["lower"].pop()
        if token == "decimal":
            proof["squared"] = "1/1"
        if token == "order":
            proof["lower"].append(proof["lower"][-1])
        if token == "mask":
            proof["lower"][-1][0] = -1
        if token == "price":
            proof["lower"][-1][1] = "0x10000000000/0x1"
        if token == "copy":
            bad["rows"][0][0] = False
        reject(data, bad, token)
    truncated = solve(data, budget=0)
    if truncated["method"] == "endpoint":
        require(not check(data, truncated)["optimal"], "false optimality after a cutoff")
    p = CASES["purity"]()
    good = solve(p)
    require(good["method"] == "center" and check(p, good)["optimal"], "reflection")
    a, b = good["rows"]
    i, j = next(i for i in range(len(a)) if a[i]), next(i for i in range(len(b)) if b[i])
    for s in (i, j):
        a[s], b[s] = b[s], a[s]
    reject(p, good, "reflections")
    require(weights_for_tests([(Q(2), Q(4), 1)]) is None, "outside the linear bound")
    require(weights_for_tests([(Q(2), Q(7), 1)]) is not None, "strict log certificate")
    require(weights_for_tests([(Q(2), Q(30), 1)]) is not None, "distant high root")
    require(weights_for_tests([(Q(1, 2), Q(0), 1)]) is not None, "logarithmic test")
    inner = (Q(2, 3), Q(0), 1)
    outer = (Q(-2), Q(7), 1)
    require(weights_for_tests([inner]) is not None, "vertical strip")
    require(weights_for_tests([inner, outer]) is None, "invalid mixed interpolation")
    require(weights_for_tests([(Q(1, 2), Q(0), 1), outer]) is not None, "chord list")
    only = {"k": 3, "sites": [["2/3", 2], ["-2/3", 1]]}
    only_out = check(only, solve(only, budget=0))
    require(only_out["optimal"] and fraction_value(only_out["squared"]) == 25,
            "singleton packets")
    print("Rejected 12 changed plans, checked budget, reflection and log chord")


def check_cli(data):
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        root = Path(tmp)
        src, dst = root/"data.json", root/"out.json"
        src.write_text(encode(data), encoding="utf-8")
        def run(script, *args):
            return subprocess.run([sys.executable, "-BSO", str(HERE/script), str(src),
                                   str(dst), *args], capture_output=True).returncode
        require(run("solve.py") == 0 and run("confirm.py") == 0, "CLI solve")
        saved = dst.read_bytes()
        require(run("solve.py") != 0 and run("solve.py", "--resume") == 0, "CLI resume")
        require(run("solve.py", "--resume", "--budget", "-1") != 0 and
                dst.read_bytes() == saved, "negative budget on resume")
        src.write_text(encode(CASES["purity"]()), encoding="utf-8")
        require(run("solve.py", "--resume") != 0 and run("confirm.py") != 0
                and saved == dst.read_bytes(), "stale certificate")
    print("CLI checked fresh, existing and wrong-input records")


def probe_tests():
    count = 0
    for src in sorted((ROOT/"comparison"/"source").glob("*.json")):
        if src.name.endswith(".proof.json"):
            continue
        raw = read(src)
        data = {"k": raw["k"], "quadratics": raw["types"]}
        plan = solve(data, bits=32)
        out = check(data, plan)
        alt = read(ROOT/"comparison"/"paired"/src.name)
        require(out["selected"] == 1 and not out["optimal"]
                and plan["certificate"]["options"][1] == alt, "probe comparison "+src.stem)
        if not count:
            bad = deepcopy(plan)
            bad["certificate"]["selected"] = 0
            reject(data, bad, "winner")
        count += 1
    require(count == 14, "missing two-probe example")
    print("Certified selections matched all", count, "reflected-pair records")


def test_center_display():
    m = 10**2200
    for sign in (1, -1):
        x = sign*(2+Q(1, m))
        y = -sign*(2+Q(1, m+1))
        data = {"k": 2, "sites": [[str(x), 2], [str(y), 2]]}
        result = check(data, solve(data))
        require(result["method"] == "center" and result["optimal"], "long center")
        value = result["center"]
        if "0x" in value:
            a, b = value.split("/")
            c = Q(int(a, 16), int(b, 16))
        else:
            c = Q(value)
        require(c == (x+y)/2, "wrong center display")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--probes", action="store_true")
    args = ap.parse_args()
    if args.probes:
        probe_tests()
    else:
        data, plan = verify_small()
        other_cases()
        controls(data, plan)
        check_cli(data)
        test_center_display()
        print("Both signs of a center with a 4401-digit denominator checked")


if __name__ == "__main__":
    main()
