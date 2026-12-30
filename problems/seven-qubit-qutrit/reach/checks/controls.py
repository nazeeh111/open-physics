"""Exercise recognizers, equivalence, changes of labels and rejection of false maps."""
import argparse
from copy import deepcopy
import importlib.util
from itertools import permutations
import json
from pathlib import Path
from subprocess import run, PIPE
import sys

ROOT = Path(__file__).resolve().parents[1]


def load(name):
    f = ROOT/name
    spec = importlib.util.spec_from_file_location(f.stem, f)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


C = load("checks/classify.py")
V = load("audit/verify.py")


def test(ok, why):
    if not ok:
        raise ArithmeticError(why)


def reject(f, reason):
    try:
        f()
    except ValueError as e:
        test(reason in str(e), str(e))
        return 1
    raise ArithmeticError("unexpected acceptance of "+reason)


def transformed(name, order, value=(2, 1)):
    # Build the input by adding product states directly. All gates are
    # nonscalar, nonunitary Gaussian-integer matrices with nonzero determinant.
    n = len(order)
    form = V.represented(n, name, None if name != "F1111" else ["-1", "-1"])
    if name == "F1111":
        form["00011"] = value
    result = {}
    for string, z in form.items():
        terms = {"": z}
        for i in order:
            u = ((1, 1), (i+2, 0)) if string[i] == "0" else ((-1, 1), (1, i+1))
            terms = {s+str(t): V.times(a, u[t]) for s, a in terms.items() for t in (0, 1)}
        for k, t in terms.items():
            V.accumulate(result, k, t)
    return {"columns": [{k: [str(a)+"/17", str(b)+"/17"] for k, (a, b) in result.items()}]}


def checked(data, name):
    r = C.classify(C.read(json.dumps(data)))
    test(r["orbit"] == name, ("wrong orbit", name, r["orbit"]))
    V.verify(json.loads(json.dumps(r)), data)
    return r


def cli(script, args, text):
    return run([sys.executable, "-IB", str(ROOT/script), *args], input=text, text=True,
               stdout=PIPE, check=True).stdout


def controls(extended=False):
    order = (4, 1, 3, 0, 2)
    p = {}
    for name in C.TYPES:
        raw = cli("checks/classify.py", ["--example", name], "")
        out = cli("checks/classify.py", ["-", "--json"], raw)
        ans = cli("audit/verify.py", ["-"], out)
        test("All 32 amplitudes match." in ans, name)
        data = transformed(name, order)
        q = checked(data, name)
        dense = [[data["columns"][0][C.bits(i, 5)]] for i in range(32)]
        test(checked({"rows": dense}, name) == q, "dense and sparse input")
        test(C.compare(json.loads(out), q) == "equivalent", "changed representative")
        p[name] = q
        print(name, "rank", q["d2"], "three exact inputs verified", flush=True)
    for a, u in p.items():
        for b, v in p.items():
            test(C.compare(u, v) == ("equivalent" if a == b else "inequivalent"), "comparison")
    for n in (3, 4, 6, 7, 8, 9, 10):
        order_n = tuple(range(1, n)) + (0,)
        # A dense example on the smaller sizes, a sparse one on the largest.
        data = (transformed("W", order_n) if n <= 7
                else C.sparse(C.canonical("W", n)))
        checked(data, "W")
    for lam in ((2, 0), (-1, 0), (2, 1), (0, 1), (3, 4)):
        q = checked(transformed("F1111", order, lam), "F1111")
        test(q["parameter"] == p["F1111"]["parameter"] if lam == (2, 1)
             else C.compare(p["F1111"], q) == "inequivalent", "four points")
    q = checked(transformed("F1111", order, (-1, -1)), "F1111")
    test(C.compare(q, p["F1111"]) == "equivalent", "reordered cross ratio")
    outside = C.classify(C.read('{"columns":[{"00000":1,"11111":1}]}'))
    test(outside["d2"] == 32 and outside["orbit"] is None, "cat state")
    test(C.compare(outside, outside) == "equivalent", "identical input")
    outside2 = C.classify(C.read('{"columns":[{"00000":2,"11111":1}]}'))
    test(C.compare(outside, outside2) == "unresolved", "scope of comparison")
    unit = C.classify(C.read('{"columns":[{"00000":1}]}'))
    test(unit["status"] == "factors across a cut" and unit["d2"] == 16, "product")
    test(C.classify(C.read('{"columns":[{"000000":1,"111111":1}]}'))["orbit"] is None,
         "non-W state")
    failures = 0
    ref = p["F1111"]
    for key, val, reason in [
        ("d2", 27, "rank"),
        ("pair_ranks", [2]*10, "rank"),
        ("parameter", [1, 0], "coincident"),
        ("parameter", [2, 1], "noncanonical"),
        ("parameter", [-1, 0], "amplitude"),
        ("input_site_for_output", [1]*5, "permutation"),
        ("status", "unknown", "positive"),
    ]:
        bad = {**ref, key: val}
        failures += reject(lambda: V.verify(bad), reason)
    bad = deepcopy(ref)
    bad["local_maps"][0][0] = bad["local_maps"][0][1]
    failures += reject(lambda: V.verify(bad), "singular")
    bad = deepcopy(ref)
    bad["local_maps"][0][0] = [C.encode(C.mul((-1, 0), C.number(z)))
                               for z in bad["local_maps"][0][0]]
    failures += reject(lambda: V.verify(bad), "amplitude")
    failures += reject(lambda: V.verify(ref, p["S"]["input"]), "differs")
    failures += reject(lambda: V.verify(outside), "positive")
    for text, reason in [
        ('{"columns":[{"100":1,"100":2}]}', "duplicate"),
        ('{"columns":[{"000":false}]}', "integer"),
        ('{"columns":[{"000":3.0}]}', "integer"),
        ('{"columns":[{"000":0}]}', "zero"),
        ('{"columns":[{"100":"1/0"}]}', "integer"),
        ('{"columns":[{"00x":1}]}', "bit string"),
        ('{"columns":[{"000":1,"01":1}]}', "bit string"),
        ('{"columns":[{"000":1},{"011":1}]}', "one nonempty"),
        ('{"rows":[[1],[1],[0]]}', "2^n rows"),
    ]:
        failures += reject(lambda: C.read(text), reason)
    invalid = {"columns": [{"100": "\u0661", "010": 1, "001": 1}]}
    w3 = C.classify(C.canonical("W", 3))
    failures += reject(lambda: C.read(json.dumps(invalid)), "integer")
    failures += reject(lambda: V.verify(w3, invalid), "exact rational")
    test(failures == 22, "negative control count")
    boundary = C.classify(C.read('{"columns":[{"00000":1,"11110":1,"11101":1}]}'))
    test(boundary["d2"] == 29 and boundary["orbit"] is None, "missing triple singletons")
    print("Witnesses checked for W from 3 through 10 sites and six parameters of F1111.")
    print("Deliberate failures rejected", failures, flush=True)
    if extended:
        for name in C.TYPES:
            for perm in permutations(range(5)):
                # Sparse, nontrivially permuted words. Avoid repeating dense examples.
                x = C.canonical(name)
                y = [x[sum(((j >> i) & 1) << k for i, k in enumerate(perm))]
                     for j in range(32)]
                checked(C.sparse(y), name)
            print(name, "all 120 permutations verified", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--permutations", action="store_true")
    controls(parser.parse_args().permutations)
