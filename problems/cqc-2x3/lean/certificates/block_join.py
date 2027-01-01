"""Keep the prototype data and isolate the structural join at each bounded leaf.

Use this generator only for new bounded addresses. The existing archives
still use the corresponding original generators. Kernel proofs retain
the same shape checks, gates, 98 jet equalities, two matrix tests and
the original packed input. No computed decision is assumed.
"""
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from cut_jets import leaves, path, steps as original
from entry_jets import ref
from record_replay import require
import json

FRESH=frozenset(json.loads((HERE/"batches/wide.json").read_bytes())["addresses"])


def steps(i, entry, guards):
    label, r = entry[:2]
    require(type(i) is int and 0 < i < 992 and label.startswith("rB"), "bounded index")
    unit = (0, ref.UNIT)
    work = {}
    for j, (bits, a, b, x, z, pattern) in enumerate(leaves(r["tree"], unit, unit)):
        start = f"ProofMatrix{i:04d}Part{j+1}00"
        require(start not in work, "duplicate")
        work[start] = (bits, a, b)
    seen = set()
    for name, text in original(i, entry, guards):
        if name[:-2] in work and name[-2:] in ("10", "99"):
            require(name not in seen, name)
            seen.add(name)
            bits, a, b = work[name[:-2]]
            if name.endswith("10"):
                old = text[text.index("def system0"):text.index("theorem shape0")]
                require("def low0" in old and "def high0" in old and
                        text.startswith("import CQC.SplitBlocks\n"), "unexpected interface")
                text = text.replace("import CQC.SplitBlocks\n","import CQC.BlockAssembly\n",1)
                text = text.replace(old, """noncomputable def low0 := Blocks.low datum0 plan0
noncomputable def high0 := Blocks.high datum0 plan0

""")
            else:
                old = text[text.index("theorem sameN0"):text.index("\nend ")]
                require("theorem sameD0" in old and "theorem leaf0" in old and
                        f"matrix{i}at{bits}0" in old, "unexpected join")
                text = text.replace(old, f"""theorem leaf0 :
    (blocks {label} (Enclose.Words.Archive.input {i})).checked {path(bits)} :=
  Blocks.pack (s := plan0) (x := {a}) (z := {b})
    (N := witnessN) (D := witnessD) (L := datum0) rfl rfl matrix{i}at{bits}0
    checkN0row0 checkN0row1 checkN0row2 checkN0row3 checkN0row4 checkN0row5 checkN0row6
    checkD0row0 checkD0row1 checkD0row2 checkD0row3 checkD0row4 checkD0row5 checkD0row6
    low0Pass high0Pass
""")
        yield name, text
    require(seen == {k+tag for k in work for tag in ("10", "99")}, "incomplete joins")
