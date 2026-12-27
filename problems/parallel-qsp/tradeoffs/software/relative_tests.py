"""Negative controls, a missed grid peak, and optional resumption tests."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
from math import cos, pi
from pathlib import Path
from tempfile import TemporaryDirectory

from check import load, insist, rational, multiply, evaluate, target
from relative_check import verify
from large_relative import verify as large

ROOT = Path(__file__).resolve().parents[1]/"relative"


def specimen(k, q):
    folder = ROOT/f"edge-{k}-{q}"
    return load(folder/"input.json"), load(folder/"proof.json")


def reject(f, *args):
    try:
        f(*args)
    except (ValueError, KeyError, ArithmeticError, TypeError, IndexError):
        return
    raise ValueError("accepted altered evidence")


def mutate(proof, path, new):
    p = deepcopy(proof)
    item = p
    for step in path[:-1]:
        item = item[step]
    item[path[-1]] = new
    return p


def grid():
    # Cosines only propose intervals. Each sign change of U_143
    # isolates a node, and the degree proves completeness.
    b = 1 << 58

    def value(y):
        p, r = 1, 2*y
        for _ in range(2,144):
            p, r = r, 2*y*r-b*b*p
        return r

    prev = b
    yield Q(1), Q(0)
    for j in range(1,144):
        c = round(b*cos(pi*j/144))
        a, z = c-1024, c+1024
        insist(-b < a < z < prev and value(a)*value(z)<0, "node isolation")
        yield Q(c,b), Q(1024,b)
        prev = a
    yield Q(-1), Q(0)


def missed():
    data, proof = specimen(4,5)
    bad = load(ROOT/"coarse.json")
    start = proof["trials"][bad["start"]]
    # The first eight objects are the prescribed ones.
    core = [[Q(1,4), Q(1,2), Q(1,4)]]+[[Q(1,16),Q(-5,8),Q(25,16)]]*7
    p = [1]
    for f in core:
        p = multiply(p,f)
    insist(p == target(data)[2], "base polynomial")
    for pair in bad["slopes"]:
        x, y = map(rational, pair)
        v = x*x+y*y
        core.append([1-2*x+v, 2*x-2*v, v])
    points = list(grid())
    polys = []
    for row in start["bins"]:
        p = [1]
        for i in row:
            p = multiply(p,core[i])
        lip = sum(i*abs(c) for i,c in enumerate(p))
        insist(all(evaluate(p,x)+lip*err <= 1 for x,err in points), "sampled maximum")
        polys.append(p)
    insist(evaluate(polys[0],Q(-7323,10000)) > Q("1.00018") and
           evaluate(polys[2],Q(9999,10000)) > Q("1.00000014"), "missed peaks")
    print("All 145 cosine nodes pass, two rational probes exceed one.")


def controls():
    inp, proof = specimen(4,5)
    stats = verify(inp, proof)
    insist(stats["multiplier"] == Q("0.99") and stats["optimal"], "positive control")
    prefix = ["trials", proof["choice"]]
    changes = [
        (["target","tol"], "1/50"),
        (["target_roots",1,"multiplicity"], 12),
        (["norm",1], "1"),
        (["choice"], "original"),
        (prefix+["bins",0,0], 1),
        (prefix+["quotient",0], "1"),
        (prefix+["slopes",0,1], "1/3"),
        (prefix+["witnesses",0,1], "1"),
        (["trials","tilt-6-4","form","gamma"], "1/200"),
        (["trials","cycle-3-4","form"], [2,6]),
        (["compiled","factors",0,"real",0], "1/3"),
        (["compiled","factors",0,"imag",0], "2"),
        (["compiled","quotient",1], "1/1048576"),
        (["compiled","multiplier"], "989/1000"),
        (["compiled","dilation"], "-1"),
    ]
    for path, data in changes:
        reject(verify, inp, mutate(proof,path,data))
    reject(verify, dict(inp,relative_error="1/200"), proof)
    reject(verify, dict(inp,q=4), proof)
    proof = load(ROOT/"large.json")
    large(proof)
    for path,data in [(["rows",0,0],2),(["alpha"],"1/8"),(["cos",0,0],"1/2"),
                      (["cosh",0], "1"),(["extra"],5)]:
        reject(large, mutate(proof,path,data))
    print(len(changes)+7, "alterations rejected")


def generation():
    from relative import solve
    from poly import save, to_cheb, power, T
    inp, _ = specimen(2,6)
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"partial.json"
        part = solve(inp, limit=2)
        save(path, part)
        before = path.read_bytes()
        first = verify(inp, load(path))
        full = solve(inp, checkpoint=load(path))
        resumed = solve(inp, checkpoint=full)
        win = verify(inp, resumed)
        insist(win["algebraic"] == (Q("0.99"),)*2 and
               win["algebraic"][1] < first["algebraic"][0], "no resumed optimum")
        insist(path.read_bytes() == before, "replaced source")
        narrow, small = specimen(4,5)
        wide, saved = specimen(4,6)
        from relative import compatible
        bare = deepcopy(saved)
        previous = bare["choice"]
        del bare["trials"][previous]
        bare["choice"] = "cycle-2-4"
        # Recreate the predecessor using its original winning cycle.
        from relative import exact_zero_program
        ent = bare["trials"]["cycle-2-4"]
        ent["quotient"] = list(map(Q, ent["quotient"]))
        bare["compiled"] = exact_zero_program(target(wide)[2], [(Q(-1), Q(0))]+
                                            [(Q(1,5), Q(0))]*7, ent, Q("0.01"))
        insist(verify(wide, bare)["multiplier"] > Q("0.99"), "baseline for reuse")
        warm = compatible(wide, bare, small, 28)
        insist(verify(wide, warm)["multiplier"] == Q("0.99"), "lower-cap reuse")
        # Reopening the wider search must keep both exact equalities even
        # when the earlier alphabetical winner tied only algebraically.
        for prior in (None, small):
            kept = solve(wide, checkpoint=saved, reuse=prior, adjust=0)
            stats = verify(wide, kept)
            insist(stats["choice"] == saved["choice"] and
                   stats["scaled_cost"] == stats["algebraic"] == (Q("0.99"),)*2 and
                   stats["multiplier"] == Q("0.99") and
                   kept["compiled"] == saved["compiled"], "lost a tied implementation")
        bare["trials"][previous] = saved["trials"][previous]
        replaced = solve(wide, checkpoint=bare, reuse=small, adjust=0)
        insist(verify(wide, replaced)["multiplier"] == Q("0.99"), "stale reuse name")
        no_program = solve(wide, checkpoint=saved, dyadic=False, adjust=0)
        insist("compiled" not in no_program and verify(wide, no_program)["optimal"],
               "algebraic-only resume")
        reject(compatible, narrow, small, saved, 28)
        reject(compatible, wide, bare, mutate(small, ["target","tol"], "1/8"), 28)
        reject(solve, dict(inp, relative_error="0"), 28, 20, 19043, load(path))
        reject(solve, inp, 28, 20, 19043, load(path), 1)
    wave = dict(k=2, q=5, coefficients=to_cheb(power(T(8),2)),
                basis="chebyshev",relative_error="1/100")
    p = solve(wave)
    insist("compiled" not in p and verify(wave,p)["relative_error"] <= Q("0.01"),
           "irrational case")
    for a in ([1],[0]*10+[1],[1,0,2,0,1]):
        raw = dict(k=3, q=2, coefficients=a, relative_error="0")
        insist(verify(raw, solve(raw))["compiled_error"] == 0, "zero tolerance")
    print("Resumption, irrational roots, constants, repeated roots and exact tolerance passed.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--generate", action="store_true")
    args = ap.parse_args()
    missed()
    controls()
    if args.generate:
        generation()
