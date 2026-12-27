"""Replay or generate the extra direct factorization trials."""
from pathlib import Path
import argparse
from itertools import combinations
from fractions import Fraction as Q
from math import prod
import check
from check import insist, load
from report import BASE, decimal, as_csv

CASES = ["width-8-6", "width-16-6", "complex-4-6", "edge-4-8", "entropy-3-8"]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=BASE.parent/"extra")
    ap.add_argument("--generate", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--history", action="store_true", help="regenerate the proposals")
    arg = ap.parse_args()
    if arg.generate:
        arg.root.mkdir(parents=True, exist_ok=True)
    rows = []
    for name in CASES:
        directory = BASE/name
        inp = load(directory/"input.json")
        outfile = arg.root/(name+".json")
        if arg.history or (arg.generate and not outfile.exists()):
            from improve import improve
            from run import generate
            from poly import save
            import json
            original = directory/"exact.json"
            old = load(original) if original.exists() else generate(inp)
            new = improve(inp, old)
            check.verify(inp, new)
            if arg.generate and not outfile.exists():
                save(outfile, new)
            insist(load(outfile) == json.loads(json.dumps(new, default=str)), "trial drift")
        proof = load(outfile)
        res = check.verify(inp, proof)
        alts = res["alternatives"]
        previous = min(v[1] for a, v in alts.items()
                       if not a.startswith("pack-") and a != "determinant")
        insist(res["amplitude"][1] <= previous, "higher after improvement")
        d = (len(proof["polynomial"])-1)//2
        insist(proof["improved"]["active"] == (d+inp["q"]-1)//inp["q"], "compressed count")
        rows.append(dict(case=name, before=decimal(previous),
                         determinant=decimal(alts["determinant"][1]),
                         best=decimal(res["amplitude"][1]), choice=proof["choice"],
                         active=sum(bool(g) for g in proof["bins"][proof["choice"]])))
        print(name, res["choice"], rows[-1]["best"], flush=True)
    path = arg.root/"costs.csv"
    data = as_csv(rows)
    if arg.write:
        path.write_text(data)
    insist(path.read_bytes() == data.encode(), "additional table differs")


if __name__ == "__main__":
    main()
