"""Compare every surviving guard, witness table and join on real rows."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from triangle_rows import transform, steps, require, full_steps
from matrix_archive import load
from direction_archive import files
import gzip
import json
from hashlib import sha256
import re
from kernel_batch import stages, ready_groups


def entries():
    # The matrix generators are independent of the disk calculations.
    # Read the actual disk tickets too, so the original staging code sees
    # the same four-field entries as in a full run.
    directions = {}
    for f in files():
        with gzip.open(f, "rt") as stream:
            for name, back, _, ticket in json.load(stream):
                key = ("r"+name, back)
                require(key not in directions, "duplicate disk direction")
                directions[key] = ticket
    require(len(directions) == 3226, "disk directions")
    items = sorted((key, record, directions[key, 1], directions.get((key, 0)))
                   for g in load().values() for key, record in g["entries"].items()
                   if key.startswith("rB"))
    require(len(items) == 992, "bounded row count")
    return items


def sources(i, r):
    guards = {n:s for j,n,s in stages(i, r, original=True) if j == 0}
    raw = list(full_steps(i, r, guards))
    new = list(steps(i, r, guards))
    leaves = r[1]["leaves"]
    require(len(raw) == 19*leaves+1 and len(new) == 7*leaves+1, "module count")
    bodies = dict(new)
    require(len(bodies) == len(new) and new[-1] == raw[-1], "root")
    for j in range(leaves):
        part = raw[19*j:19*j+19]
        out = new[7*j:7*j+7]
        require(out[0] == part[0] and out[2:4] == part[2:4], "guard and two sides")
        require(out[1][1] == "import CQC.JetTriangle\n"+part[1][1].replace("\ndef ", "\nnoncomputable def "), "data")
        require(out[4][0] == part[4][0] and out[5][0] == part[11][0], "numbering")
        for q in (4, 5):
            text = out[q][1]
            require(text.count("decide +kernel") == text.count("Triangle.restore rfl") == 1,
                    out[q][0])
        require("Blocks.attach " in out[6][1] and "low0Pass high0Pass" in out[6][1], "join")
    stream = [(0, name, text) for name, text in new]
    grouped = list(ready_groups(stream, True))
    require([v for group in grouped for v in group] == stream and
            sum(len(g) == 2 for g in grouped) == leaves, "schedule")
    for damaged in [raw[1:],raw[:8]+raw[9:],raw+[raw[-1]],raw[:5]+raw[4:]]:
        try:
            list(transform(i, r, damaged))
        except (RuntimeError, ValueError):
            pass
        else:
            raise ValueError("damaged input accepted")
    print(i, r[0], leaves, "leaves", len(raw), "to", len(new), "modules")
    return new


def match(trial, record):
    names = [n for n, _ in trial]
    reports = record["reports"]
    require(names == [item["name"] for item in reports] and len(set(names)) == 8,
            "receipt names")
    require(set(record["inputs"]) == set(names) | {"JetReflection", "JetTriangle"},
            "full input set")
    for name in ["JetReflection", "JetTriangle"]:
        actual = sha256((HERE/"CQC"/(name+".lean")).read_bytes()).hexdigest()
        require(actual == record["inputs"][name], name)
    for (n, text), item in zip(trial, reports, strict=True):
        require(item["label"] == "rB03_0153" and item["address"] == 560, n)
        require(sha256(text.encode()).hexdigest() == item["source"] == record["inputs"][n], n)
        theorem = re.findall(r"^#print axioms (\S+)$", text, re.M)
        require(len(theorem) == 1 and item["report"].startswith("'"+theorem[0]+"' ") and
                re.fullmatch(r"'[^']+' depends on axioms: \[propext(?:, Classical\.choice)?"
                             r"(?:, Quot\.sound)?\]", item["report"]), n)


def export(trial, dest):
    require(not dest.exists() and not dest.is_symlink(), "use a fresh directory")
    src = dest/"CQC"
    src.mkdir(parents=True)
    for name in ["JetReflection", "JetTriangle"]:
        p = HERE/"CQC"/(name+".lean")
        (src/p.name).write_bytes(p.read_bytes())
    for name, text in trial:
        (src/(name+".lean")).write_bytes(text.encode())
    order = ["JetReflection", "JetTriangle"] + [n for n, _ in trial]
    (dest/"order.txt").write_text("\n".join(order)+"\n")
    print("Wrote ten Lean sources and their build order to", dest)


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="write the ten source files to an unused path")
    args = parser.parse_args()
    rows = entries()
    for i in [1, 215, 511, 587]:
        sources(i, rows[i])
    trial = sources(560, rows[560])
    receipt = json.loads((HERE/"triangle-report.json").read_text())
    match(trial, receipt)
    for bad in [trial[::-1], trial[:-1], trial[:-1]+[(trial[-1][0], trial[-1][1]+" ")]]:
        try:
            match(bad, receipt)
        except (ValueError, RuntimeError):
            pass
        else:
            raise ValueError("accepted damaged evidence")
    print("Both helper sources and all eight matrix declarations for 560 match the Linux run.")
    print("This checks the sources and transcript. It does not run Lean.")
    if args.export is not None:
        export(trial, args.export)


if __name__ == "__main__":
    main()
