"""Write the concrete Lean table of matrix trials in the order of VisitOrder.

Each number encodes the nine pivot permutations for one matrix, in row
order. The Lean test checks the decoded indices and the actual pivots.
The generation and readback steps make no numerical assertion.
"""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from matrix_plans import unique
from matrix_replay import render
from record_replay import require
from visit_index import identifiers


def word(rows):
    digits = "".join(rows)
    value = sum(int(d) << (4*i) for i, d in enumerate(digits))
    require(f"{value:0{len(digits)}x}"[::-1] == digits, "digit order")
    return hex(value)


def encode(tree):
    if len(tree) == 2:
        return f"(.leaf {word(tree[0])} {word(tree[1])})"
    require(len(tree) == 3 and tree[0] in ("first", "second"), "split")
    return f"(.{tree[0]} {encode(tree[1])} {encode(tree[2])})"


def flat(tree):
    if len(tree) == 2:
        return ["L", "".join(tree[0]), "".join(tree[1])]
    return ["X" if tree[0] == "first" else "Z", *flat(tree[1]), *flat(tree[2])]


def load(plans, records):
    """The visit labels set the order, even if the JSON keys were reordered."""
    names, _ = identifiers(records)
    seen = {}
    for f in sorted(plans.glob("*.json")):
        obj = json.loads(f.read_text(), object_pairs_hook=unique)
        for name, entry in obj["entries"].items():
            require(name not in seen, "repeated "+name)
            seen[name] = entry
    require(set(names) == set(seen), "record list")
    return [(n, seen[n]) for n in names]


def source(rows):
    lines = ["import CQC.MatrixWords", "", "set_option maxRecDepth 65536",
             "set_option maxHeartbeats 16000000", "",
             "namespace CQC.Cover.Boxes.Enclose.Words.Archive", ""]
    chunks = []
    expected = []
    total = 0
    for start in range(0, len(rows), 16):
        tag = f"block{start}"
        chunks.append(tag)
        lines.append(f"def {tag} : List Input := [")
        parts = []
        for name, entry in rows[start:start+16]:
            terms = entry["terms"]
            require(type(terms) is list and len(terms) == 4, name+" lengths")
            render(name, entry, terms)
            prefix = ",".join(map(str, terms))
            parts.append(f"  ⟨{prefix},{encode(entry['tree'])}⟩")
            expected.append(" ".join([*map(str, terms), *flat(entry["tree"])]))
            total += entry["leaves"]
        lines += [",\n".join(parts)+"]", ""]
    require(rows, "empty table")
    size = len(rows)
    lines += ["def rows : List Input :=", "  "+" ++\n  ".join(chunks), "",
              f"theorem size : rows.length = {size} := by decide +kernel",
              f"theorem leaves : (rows.map (fun p => count p.tree)).sum = {total} :="
              " by decide +kernel", "",
              f"def input (i : Fin {size}) : Input := rows.get ⟨i.val, size.symm ▸ i.isLt⟩", "",
              "#print axioms size", "#print axioms leaves", "",
              "end CQC.Cover.Boxes.Enclose.Words.Archive", ""]
    return "\n".join(lines), "\n".join(expected)+"\n"


def generate(plans, folder):
    rows = load(plans, folder)
    require(len(rows) == 1753, "incomplete archive")
    text, expected = source(rows)
    with (folder/"MatrixTable.lean").open("x") as f:
        f.write(text)
    return expected
