"""Generate the finite index and its expansion to the exact rectangle itinerary."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from tiles import need


def identifiers(src):
    names = []
    chunks = []
    for f in sorted(src.glob("Record[BTU][0-9][0-9].lean")):
        group = f.stem[6:]
        names_here = re.findall(r"^def (r[BTU]\d\d_\d{4}) : Entry :=", f.read_text(), re.M)
        need(names_here and names_here == [f"r{group}_{i+1:04d}" for i in range(len(names_here))],
             "nonconsecutive record labels "+group)
        chunks.append((len(names), "group"+group, names_here))
        names.extend(names_here)
    need(len(chunks) == 26 and len(names) == len(set(names)) == 1753, "index size")
    return names, chunks


def choices(items, var):
    """A binary tree of comparisons with the first index of the right child."""
    if len(items) == 1:
        return items[0][1]
    middle = len(items)//2
    l = choices(items[:middle], var)
    h = choices(items[middle:], var)
    return f"(if {var} < {items[middle][0]} then {l} else {h})"


def write(folder, name, lines):
    need(not (folder/(name+".lean")).exists(), name+" already exists")
    data = [*lines, "", "end CQC.Cover.Boxes.Recorded.Index", ""]
    (folder/(name+".lean")).write_text("\n".join(data))


def header(*deps):
    return [*("import CQC."+n for n in deps), "", "set_option maxHeartbeats 16000000",
            "set_option maxRecDepth 65536", "", "namespace CQC.Cover.Boxes.Recorded.Index", ""]


def generate(src, dest):
    names, chunks = identifiers(src)
    dest.mkdir(parents=True, exist_ok=True)
    keys = {n: i for i, n in enumerate(names)}
    table = header("VisitIndex")
    mapping = header("VisitTable", "TileItinerary")
    for start, label, items in chunks:
        values = list(enumerate(items, start))
        arg = "k" if len(items) > 1 else "_k"
        mapping.extend([f"def {label} ({arg} : Nat) : Entry := {choices(values, arg)}", ""])
    branches = [(i, n+" k") for i, n, _ in chunks]
    mapping.extend(["def entry (id : Fin 1753) : Entry :=", "  let k := id.val",
                    "  "+choices(branches, "k"), ""])
    text = (src/"TileItinerary.lean").read_text()
    parts = re.findall(r"def slab(\d+) : List Visit := \[\n(.*?)\ntheorem slab", text, re.S)
    seen = set()
    files = []
    visits = total = 0
    for num, body in parts:
        lines = []
        for row in re.findall(r"⟨\d+,\d+,\d+,\[([^]]+)\]⟩", body):
            using = [keys[item] for item in row.split(",")]
            visits += 1
            total += len(using)
            seen.update(using)
            lines.append("  ["+",".join(map(str, using))+"]")
        key = "ids"+num
        files.append(key)
        table += [f"def {key} : List (List (Fin 1753)) := [", ",\n".join(lines)+"]", ""]
        mapping += [f"theorem {key}_eq : {key}.map (List.map entry) =",
                    f"    slab{num}.map Visit.entries := rfl", ""]
    need(len(files) == 21 and visits == 250 and total == 5421 and seen == set(range(1753)),
         "incomplete index")
    table += ["def keys : List (List (Fin 1753)) :=", "  "+" ++\n  ".join(files), "",
              "theorem size : keys.length = 250 ∧ keys.flatten.length = 5421 := by decide +kernel",
              "theorem used : complete keys = true := by decide +kernel", "",
              "#print axioms size", "#print axioms used"]
    mapping += ["theorem rows : keys.map (List.map entry) = itinerary.map Visit.entries := by",
                "  simp only [keys,itinerary,List.map_append,",
                "    "+",\n    ".join(n+"_eq" for n in files)+"]", "",
                "theorem exactly (P : Entry → Prop) :",
                "    (∀ i, P (entry i)) ↔ ∀ s ∈ itinerary, ∀ r ∈ s.entries, P r :=",
                "  visits used rows P", "",
                "#print axioms exactly"]
    write(dest, "VisitTable", table)
    write(dest, "VisitOrder", mapping)
    return ["VisitTable", "VisitOrder"]
