"""Generate a Lean input from a proposed tree, or check the fixed guard examples.

Only a successful Lean invocation establishes the matrix test. The C++ run,
the guide files, truncation heuristics and generated source alone do not.
"""
import argparse
from hashlib import sha256
import json
import math
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import record_replay
from record_replay import require


def steps(r):
    require(0 <= r < 1, "invalid squared radius")
    if r == 0:
        return 6
    # This is the direct series, including in the near-boundary tail.
    return max(8, min(40000, math.ceil((-17 + 2*math.log1p(-r))/math.log(r))))


def truncations(name, box):
    # These bounds select the number of terms only. The actual error
    # and radius are calculated and checked in Lean with integer bounds.
    _, right, _, high = box
    a = (right/100000000)**2
    b = (high/100000000)**2
    if name[1] == "B":
        return (steps(a), steps(b), 0, 0)
    if name[1] == "T":
        return (steps(a), 0, 0, steps(a+b))
    return (steps(a), steps(b), steps(a+b), steps(a+b))


def schedule(words, size):
    require(type(words) is list and len(words) == 9, "expect nine controls")
    require(all(type(w) is str and sorted(w) == list("012345678"[:size])
                for w in words), "bad pivot permutation")

    def word(w):
        return "order [" + ",".join(w) + "]"

    if len(set(words)) == 1:
        return "fun _ _ => " + word(words[0])
    if len(set(words[:6])) == 1 and len(set(words[6:])) == 1:
        return "fun i _ => if i = 2 then " + word(words[6]) + " else " + word(words[0])
    table = ["![" + ",".join(map(word, words[i:i+3])) + "]" for i in (0, 3, 6)]
    return "![" + ",\n    ".join(table) + "]"


def render(name, obj, terms=None):
    require(re.fullmatch(r"r[BTU][0-9]{2}_[0-9]{4}", name), name)
    group, index = name[1:].split("_")
    kind = group[0]
    low, high, lemma = {
        "B": (5, 9, "bounded_checked (by decide +kernel)"),
        "T": (4, 6, "tail_checked"),
        "U": (5, 8, "unrestricted_checked (by decide +kernel)"),
    }[kind]
    terms = terms if terms is not None else (obj["terms"] if "terms" in obj else truncations(name, obj["box"]))
    require(len(terms) == 4 and all(type(t) is int and 0 <= t <= 40000 for t in terms),
            "wrong term counts")
    ns = "Replay" + group + "_" + index
    defs = []
    ids = {}

    def tree(a, level):
        require(type(a) is list and level <= 14, "bad split tree")
        if len(a) == 3:
            require(a[0] in ("first", "second"), "bad split direction")
            l, n, d = tree(a[1], level+1)
            r, m, e = tree(a[2], level+1)
            return f"(.{a[0]} {l} {r})", n+m, max(d, e)
        require(len(a) == 2, "bad leaf")
        spec = ",".join(map(str, terms)) + "," + schedule(a[0], low) + ",\n    " + schedule(a[1], high)
        if spec not in ids:
            key = "plan" + str(len(ids))
            ids[spec] = key
            defs.append(f"def {key} : Steps {low} {high} :=\n  ⟨{spec}⟩\n")
        return "(.leaf " + ids[spec] + ")", 1, level

    root, count, depth = tree(obj["tree"], 0)
    require(count == obj["leaves"] and depth == obj["depth"], "wrong leaf count or depth")
    lines = [f"import CQC.Record{group}", f"import CQC.BoundCheck{kind}", "",
             "set_option maxRecDepth 65536", "set_option maxHeartbeats 16000000", "",
             "noncomputable section", f"namespace CQC.Cover.Boxes.Enclose.{ns}",
             "open CQC.Cover.Grid Recorded", "",
             "def order {n : ℕ} (l : List (Fin n)) : List (Elimination.Pivot (Fin n)) :=",
             "  l.map (fun i => ⟨i,fun _ _ => false⟩)", "", *defs,
             f"def tree : Cuts (Steps {low} {high}) := {root}", "",
             "theorem complete :",
             f"    tree.verify (fun s a b => run{kind} {name} s ({name}.leaf a b)) = true := by",
             "  decide +kernel", "",
             f"theorem through : {name}.Throughout Entry.Matrices :=",
             f"  {lemma} rfl complete", "", "#print axioms complete", "#print axioms through", "",
             "end CQC.Cover.Boxes.Enclose." + ns, ""]
    return "\n".join(lines)


def proposals(folder, records, group, index, terms=None):
    sys.path.insert(0, str(record_replay.TILES.parent))
    import grams
    require(re.fullmatch(r"[BTU][0-9]{2}", group), "bad group")
    source = records / f"Record{group}.lean"
    require(source.is_file(), "no such group")
    rows = grams.read_file(record_replay.TILES / (group + ".gz"))["rectangles"]
    indices = range(1, len(rows)+1) if index is None else [index]
    modules = []
    for i in indices:
        require(1 <= i <= len(rows), "index outside group")
        block = 16*((i-1)//16)+1
        data = json.loads((folder / f"{group}.{block}.json").read_text())
        name = f"r{group}_{i:04d}"
        obj = data["entries"][name]
        require(obj["box"] == rows[i-1][0], name+" coordinates")
        text = render(name, obj, terms)
        module = f"Matrix{group}At{i:04d}"
        with (records / (module + ".lean")).open("x") as f:
            f.write(text)
        print(module, obj["leaves"], sha256(text.encode()).hexdigest(), flush=True)
        modules.append(module)
    return ["Record"+group] + modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new working directory")
    parser.add_argument("--guides", type=Path, help="matrix_guides.py output")
    parser.add_argument("--group", help="one of the 26 groups")
    parser.add_argument("--index", type=int, help="one-based record number")
    parser.add_argument("--terms", type=int, nargs=4, metavar=("NX", "NZ", "NW", "NR"),
                        help="explicit truncation lengths for each leaf")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    record_replay.generate(dest)
    if args.guides:
        require(args.group is not None, "select one group")
        names = proposals(args.guides, dest / "CQC", args.group, args.index, args.terms)
        if not args.generate_only:
            cap_replay.run(dest, names, None)
    else:
        require(args.index is None and args.group is None and args.terms is None, "supply --guides for a matrix run")
        if not args.generate_only:
            cap_replay.run(dest, ["RecordB01", "RecordU01", "RecordT01"], "MatrixGuards")
            require((dest / "reports.txt").read_bytes() == (HERE / "matrix-guard-axioms.txt").read_bytes(),
                    "guard report differs")


if __name__ == "__main__":
    main()
