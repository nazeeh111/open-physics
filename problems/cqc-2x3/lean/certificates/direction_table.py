"""Load the two disk directions (one in the tail) for the actual itinerary.

The order of the compressed input files is arbitrary. The Lean data are
indexed by the names in the record modules, in the order of VisitOrder.
The syntax and volume checks here have no role in the proof of soundness.
"""
import gzip
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from record_replay import require
from visit_index import identifiers


def ticket(row):
    def integer(s):
        require(re.fullmatch(r"0|-?[1-9][0-9]*", s), "signed integer")
        return int(s)

    def order(s):
        require(0 <= integer(s) <= 6000, "order")
        return int(s)

    require(len(row) >= 3 and row[0] == "p" and order(row[1]) > 0, "ticket")
    p = row[2:]
    if p[0] == "P":
        require(len(p) >= 3 and integer(p[1]) > 0, "scale")
        p = p[2:]
    if p[0] == "F":
        require(len(p) >= 11, "strip")
        for k in p[1:10]:
            integer(k)
        order(p[5])
        if p[10] == "S":
            require(len(p) == 12, "Schur parameter")
            integer(p[11])
        else:
            require(len(p) == 11 and p[10] in ("H", "R", "L", "K", "C", "Z"), "mode")
        return
    arity = {"M": 5, "G": 4, "N": 3, "E": 1, "A": 1}
    require(arity.get(p[0]) == len(p), "probe")
    for k in p[1:]:
        integer(k)
    if len(p) >= 3:
        order(p[2])
    if p[0] == "M":
        order(p[3])


def cells(text):
    """Check a full prefix tree, using exact dyadic volumes."""
    require(text.endswith("\n"), "missing final newline")
    pending = [(0, 0, 0)]
    total = leaves = depth = 0
    for line in text[:-1].split("\n"):
        require(pending, "trailing record")
        level = pending.pop()
        d = sum(level)
        require(d < 80, "depth")
        depth = max(depth, d)
        if line in ("x", "z", "u"):
            k = ("x", "z", "u").index(line)
            require(level[k] < (44 if k == 2 else 43), "zero-width child")
            sides = tuple(n + int(j == k) for j, n in enumerate(level))
            pending.extend([sides, sides])
        else:
            ticket(line.split(" "))
            total += 1 << (79-d)
            leaves += 1
    require(not pending and total == (1 << 79), "incomplete subdivision")
    return leaves, depth


def collect(files, names):
    directions = {}
    leaves = depth = 0
    for path in files:
        with gzip.open(path, "rt", encoding="utf-8") as f:
            data = json.load(f)
        for label, b, mode, text in data:
            name = "r" + label
            require(type(b) is int and b in (0, 1), "order flag")
            require(mode in ("plain", "tight"), "table precision")
            require((name, b) not in directions, "duplicate direction")
            n, level = cells(text)
            leaves += n
            depth = max(depth, level)
            directions[name, b] = (mode == "tight", text)
    expected = {(n, b) for n in names for b in ((1,) if n[1] == "T" else (0, 1))}
    require(len(set(names)) == len(names) and set(directions) == expected, "direction set")
    print(f"Matched {len(names)} records to {len(expected)} directions. "
          f"Counted {leaves} cells at maximum depth {depth}.", flush=True)
    return [(directions[n, 1], directions.get((n, 0))) for n in names]


def source(rows):
    """The back order comes first, as in Sweep.PairProof."""
    lines = ["import Std", "", "set_option maxRecDepth 65536",
             "set_option maxHeartbeats 16000000", "",
             "namespace CQC.Cover.Boxes.Recorded.Sweep.Archive", "",
             "abbrev Raw := Bool × String",
             "abbrev Pair := Raw × Option Raw", ""]
    chunks = []
    check = []

    def code(p):
        mode, text = p
        bit = str(mode).lower()
        check.append(bit+"\n"+text)
        return "("+bit+","+json.dumps(text)+")"

    for start in range(0, len(rows), 16):
        tag = f"block{start}"
        chunks.append(tag)
        lines.append(f"def {tag} : List Pair := [")
        parts = []
        for b, f in rows[start:start+16]:
            back = code(b)
            if f is not None:
                front = "some "+code(f)
            else:
                front = "none"
                check.append("none\n")
            parts.append("  ("+back+","+front+")")
        lines += [",\n".join(parts)+"]", ""]
    require(rows, "empty table")
    k = len(rows)
    n = k + sum(f is not None for b, f in rows)
    lines += ["def rows : List Pair :=", "  "+" ++\n  ".join(chunks), "",
              f"theorem size : rows.length = {k} := by decide +kernel",
              "theorem directions : rows.length + (rows.filterMap Prod.snd).length =",
              f"    {n} := by decide +kernel", "",
              f"def input (i : Fin {k}) : Pair := rows.get ⟨i.val, size.symm ▸ i.isLt⟩", "",
              "#print axioms size", "#print axioms directions", "",
              "end CQC.Cover.Boxes.Recorded.Sweep.Archive", ""]
    return "\n".join(lines), "".join(check)


def generate(files, folder):
    names, _ = identifiers(folder)
    rows = collect(files, names)
    require(len(rows) == 1753, "incomplete archive")
    text, expected = source(rows)
    with (folder/"DirectionTable.lean").open("x") as f:
        f.write(text)
    return expected
