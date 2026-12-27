"""Optional independent comparison to a pinned local copy of Cheng's notebook.

Only the five inspected function definitions are loaded, only from the exact
pinned file. No notebook top-level code, optimizer or external calls run here.
See PRIOR.md for the original source and identifiers.
"""
import argparse
import ast
from collections import Counter
import contextlib
import hashlib
import io
import json
from pathlib import Path
import check
from check import insist, Q

PIN = "4f61121e7deb126d60c736ea50707186491eb67b599839145a186272098e9e7e"
BASE = Path(__file__).resolve().parent.parent/"results"


def routines(path):
    import numpy as np
    buf = path.read_bytes()
    insist(hashlib.sha256(buf).hexdigest() == PIN, "unrecognized notebook")
    src = "".join(json.loads(buf)["cells"][2]["source"])
    names = {"roots_paired", "mult", "polynomialize", "even_positive_checker", "factor"}
    tree = ast.parse(src)
    tree.body = [f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name in names]
    insist({n.name for n in tree.body} == names, "notebook changed")
    env = {"np": np}
    exec(compile(tree, "pinned-cheng-functions", "exec"), env)
    return env


def one(env, proof, k):
    import numpy as np
    descending = list(reversed(check.polynomial(proof["polynomial"])))
    # Use rational input ratios so conversion to binary64 is done once at np.roots.
    with contextlib.redirect_stdout(io.StringIO()):
        result = env["factor"](descending+[0]*k, k)
    status = proof["cheng"]
    if isinstance(result, str):
        insist(result == "Not Positive Definite" and status == "odd-real", "reject status")
        return status
    insist(status != "odd-real", "unexpected notebook acceptance")
    pairs = env["roots_paired"]([a/descending[0] for a in descending])
    pts = []
    for layer in proof["roots"]:
        m, u = layer["multiplicity"], 1 << layer["precision"]
        for x, y, _ in layer["upper"]:
            pts.extend([complex(x/u, y/u)]*(m if y else m//2))
    if len(pairs) != len(pts):
        insist(status == "missing-pair", "lost pairs")
        return status
    unused, ids = set(range(len(pts))), []
    for p, _ in pairs:
        d, idx = min((abs(pts[i]-p), i) for i in unused)
        if d > 1e-6*(1+abs(p)):
            insist(status == "unmatched", "distance threshold")
            return status
        if any(pts[i] != pts[idx] and abs(pts[i]-p) <= 4*d for i in unused):
            insist(status == "ambiguous", "ambiguity threshold")
            return status
        unused.remove(idx)
        ids.append(idx)
    insist(not unused and status == "matched", "coverage")
    for j in range(k):
        original = env["mult"]([p[0] for p in pairs[j::k]])
        insist(np.array_equal(original, result[j]), "cyclic order")
    assigned = sorted(sorted(ids[j::k]) for j in range(k))
    insist(assigned == proof["bins"]["cheng"], "different objects in proposed bins")
    return status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("notebook", type=Path)
    args = parser.parse_args()
    env = routines(args.notebook)
    modes = {}
    for case in sorted(BASE.iterdir()):
        if case.is_dir():
            k = check.load(case/"input.json")["k"]
            for method in ("exact", "carrier", "mesh"):
                path = case/(method+".json")
                if path.is_file():
                    modes.setdefault(method, Counter())[one(env, check.load(path), k)] += 1
    for mode, counts in modes.items():
        print(mode, sum(counts.values()), dict(counts))


if __name__ == "__main__":
    main()
