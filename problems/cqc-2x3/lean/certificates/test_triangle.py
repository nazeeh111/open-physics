"""Compare every surviving guard, witness table and join on real rows."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from triangle_rows import transform, steps, require, full_steps
from matrix_archive import load
from kernel_batch import stages, ready_groups


def entries():
    items = sorted((key, record, "p 3 E\n", "p 3 E\n")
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


if __name__ == "__main__":
    rows = entries()
    for index in [1, 215, 511, 560, 587]:
        sources(index, rows[index])
