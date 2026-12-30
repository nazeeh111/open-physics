"""Deterministic exact examples, independent erasure checks and failure tests.

No source files are changed and no temporary certificates are required.
"""
from copy import deepcopy
import importlib.util
from itertools import combinations
import json
from pathlib import Path
from subprocess import run, PIPE
import sys

ROOT = Path(__file__).resolve().parents[1]


def load(name):
    src = ROOT/name
    spec = importlib.util.spec_from_file_location(src.stem, src)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


F = load("checks/family.py")
W = load("audit/witness.py")
E = load("checks/examples.py")
count = 0


def check(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def negative(what, fn, text):
    global count
    try:
        fn()
    except ValueError as err:
        check(text in str(err), repr(err))
        count += 1
        print("rejected", what, flush=True)
        return
    raise ValueError("unexpected acceptance of "+what)


def run_positive(name, d, k):
    data = E.example(name)
    src = json.dumps(data)
    # Use the literal command interface and round-trip JSON.
    cmd = [sys.executable, "-IB", str(ROOT/"checks/family.py"), "-",
           "-d", str(d), "-K", str(k), "--json"]
    p = run(cmd, input=src, text=True, stdout=PIPE, check=True)
    r = json.loads(p.stdout)
    check(r["extension"]["verdict"] == "constructed", name)
    ans = W.verify(r, data, k, d)
    print("independently verified", name, ans, flush=True)
    return r


def small():
    data = {"columns": [{"0000": 1, "1111": 1}, {"0011": 1, "1100": 1},
                        {"0101": 1, "1010": 1}]}
    full = F.evaluate(*F.payload(data), 2, 2)
    check(full["extension"]["verdict"] == "already reaches target", "larger input")
    check(W.verify(full, data, 2, 2) == (4, 3, 2, 4), "minimum target")
    print("Minimum two, retained all three input dimensions.", flush=True)
    r = run_positive("small", 2, 3)
    check(not r["fixed"]["orthogonal_columns"], "nonorthogonal generators")
    check(r["extension"]["remaining_dimension"] == 4, "diagonal problem")
    negative("different target", lambda: W.verify(r, target=4), "target dimension")
    negative("different distance", lambda: W.verify(r, distance=3), "distance")
    negative("unrelated input", lambda: W.verify(r, {"columns": [{"0000": 1}, {"0110": 1}]}),
             "input span changed")
    data = E.example("small")
    data["columns"][1] = data["columns"][0]
    negative("repeated input vector", lambda: W.verify(r, data), "input is not a basis")
    s = deepcopy(r)
    s["extension"]["added_superposition"].pop()
    negative("lost diagonal coefficient", lambda: W.verify(s), "wrong norm")
    s = deepcopy(r)
    # A changed amplitude must fail even when a norm is preserved.
    s["orthogonal_frame"][0]["vector"] = {"0000": 1, "0001": 1}
    negative("changed error marginal", lambda: W.verify(s), "different marginals")
    s = deepcopy(r)
    s["orthogonal_frame"][0]["vector"] = {"0000": 1, "0011": 1}
    negative("lost orthogonality", lambda: W.verify(s), "nonorthogonal")
    check(F.rational_point([[1, 1, 1], [2, 1, 3]], 2) is None, "negative weights")
    check(F.rational_point([[1, 1, 1], [-1, 1, 0]], 2) == [F.Fraction(1, 2)]*2,
          "phase-I witness")
    check(F.rational_point([[1, 1, 1], [1, 1, 2]], 2) is None, "inconsistent weights")


def steane():
    v = run_positive("steane", 3, 2)
    check(len(v["extension"]["added_superposition"]) == 8, "simplex directions")
    a = E.example("steane")
    z = F.evaluate(*F.payload(a), 3, 3)
    check(z["extension"]["verdict"] == "excluded" and len(z["extension"]["selector_support"]) == 8,
          "selector obstruction")
    s = deepcopy(v)
    s["extension"]["added_superposition"][0]["squared_coefficient"] = "-1"
    negative("negative weight", lambda: W.verify(s), "invalid term")


def phases():
    r = run_positive("axis", 3, 2)
    check(r["extension"]["remaining_dimension"] == 2, "axis rank")
    s = deepcopy(r)
    s["extension"]["added_vector"]["radicand"] = "1/11"
    negative("wrong square root", lambda: W.verify(s), "wrong norm")
    s = deepcopy(r)
    s["extension"]["added_vector"]["radicand"] = "-1"
    negative("negative radicand", lambda: W.verify(s), "invalid term")
    t = run_positive("rotated", 3, 2)
    check(t["extension"]["remaining_dimension"] == 1, "nonaxis rank")
    off = F.evaluate(*F.payload(E.example("off-circle")), 3, 2)
    check(off["extension"]["verdict"] == "excluded" and
          "inconsistent" in off["extension"]["reason"], "off-circle exclusion")
    p = E.example("plane")
    r = F.evaluate(*F.payload(p), 3, 3)
    check(r["fixed"]["valid_subspace"] and r["extension"]["remaining_dimension"] == 0,
          "third word in phase plane")
    print("The phase-plane seed passes 210 checks. No orthogonal direction remains.", flush=True)


def degenerate():
    # Append two fixed qubits to the ordinary five-qubit perfect code.
    u = {0: 1}
    for w in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"):
        x = sum(1 << i for i, c in enumerate(w) if c == 'X')
        z = sum(1 << i for i, c in enumerate(w) if c == 'Z')
        v = {i ^ x: (-1)**((i & z).bit_count())*a for i, a in u.items()}
        check(not u.keys() & v.keys(), "five-qubit cosets")
        u.update(v)
    dense = [[2*u.get(i, 0), [0, -3*u.get(i ^ 31, 0)]] for i in range(128)]
    n, cols = F.payload(dense)
    r = F.evaluate(n, cols, 3, 2)
    check(r["fixed"]["valid_subspace"] and r["fixed"]["tests"] == 210, "five plus two")
    nonzero = {w: a for w, a in r["fixed"]["scalar"].items() if a != "0"}
    check(nonzero == {"IIIIIZI": "1", "IIIIIIZ": "1", "IIIIIZZ": "1"}, "nonzero means")
    W.verify(r, dense, 2, 3)
    print("Verified all 210 scalar tests with three nonzero means and two fixed qubits.", flush=True)


def malformed():
    negative("repeated JSON label", lambda: F.read('{"columns":[{"0":1,"0":2}]}'), "duplicate")
    negative("boolean", lambda: F.payload([[True], [0]]), "exact")
    negative("floating point", lambda: F.payload([[0.5], [1]]), "exact")
    negative("bad size", lambda: F.payload([[1]]*3), "power of two")
    negative("bad fraction", lambda: F.payload([["1/0"], [0]]), "exact")
    negative("zero column", lambda: F.payload([[0], [0]]), "zero")
    negative("dependent columns", lambda: F.evaluate(*F.payload([[1, 2], [2, 4]]), 1, 2),
             "dependent")
    negative("composite modulus", lambda: F.modular_field(9), "prime")
    negative("bad field", lambda: F.modular_field(7), "prime")
    negative("size guard", lambda: F.evaluate(*F.payload(E.example("four")), e=10), "size limit")


def survey():
    data = E.example("four")
    n, cols = F.payload(data)
    r = F.evaluate(n, cols, 3, 2, 5, 2)
    m = r["lift"]
    check((m["rows"], m["columns"], m["rank_mod_prime"]) == (7168, 7385, 7168),
          "four-family lift")
    check(r["family"]["max_candidate_lines"] == 0, "incidence exclusion")
    print("Four generators, all projective directions excluded by rank 7168.", flush=True)
    g = E.example("plane")
    p = F.evaluate(*F.payload(g), 3, 3, 4, 17, solve=False)
    check(p["fixed"]["valid_subspace"], "actual qubit plane")
    # A positive modular defect is only an upper bound.
    check(p["lift"]["rank_mod_prime"] == 628, "degree-four modular rank")
    check(p["extension"]["extra_defect_bound"] == 6, "degree-four extra defect")
    print("Complex example, prime 17, degree 4. Rank", p["lift"]["rank_mod_prime"],
          "extra defect at most", p["extension"]["extra_defect_bound"], flush=True)


if __name__ == "__main__":
    malformed()
    small()
    steane()
    degenerate()
    phases()
    survey()
    print("All controls passed,", count, "deliberate failures rejected.")
