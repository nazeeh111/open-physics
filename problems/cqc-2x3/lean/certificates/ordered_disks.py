"""Kernel proofs at selected indices of the ordered disk table."""
from pathlib import Path
import argparse
import sys
import json
import re
import gzip

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import cap_replay
import direction_archive
import disk_pair
import record_replay
import visit_index
from record_replay import require

NS = "CQC.Cover.Boxes.Recorded.Sweep"


def name(label):
    return "AtDisk" + label


def address(label, index):
    require(re.fullmatch(r"[BTU][0-9]{2}_[0-9]{4}", label), "record label")
    require(type(index) is int and 0 <= index < 1753, "table index")
    return f"""import CQC.OrderedDisk
import CQC.DiskPair{label}

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

namespace {NS}.At{label}

def address : Fin 1753 := {index}

theorem record_eq : Index.entry address = r{label} := rfl

theorem pair_eq : Ordered.pair address = pair{label} := rfl

theorem success : (Ordered.pair address).run (Index.entry address) = true := by
  rw [record_eq,pair_eq]
  exact pair{label}_ok

end {NS}.At{label}
#print axioms {NS}.At{label}.record_eq
#print axioms {NS}.At{label}.pair_eq
#print axioms {NS}.At{label}.success
"""


def subset(labels):
    require(labels and len(set(labels)) == len(labels), "empty or repeated selection")
    imports = "\n".join("import CQC." + name(k) for k in labels)
    indices = ", ".join("At" + k + ".address" for k in labels)
    steps = []
    for label in labels:
        steps += ["  rw [List.all_cons, Bool.and_eq_true]",
                  f"  refine ⟨At{label}.success, ?_⟩"]
    steps.append("  rfl")
    proof = "\n".join(steps)
    return f"""{imports}

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
namespace {NS}.Selection

def indices : List Ordered.Address := [{indices}]

theorem successes : Ordered.selected indices = true := by
  unfold Ordered.selected indices
{proof}

theorem remaining : (∀ i, (Ordered.pair i).run (Index.entry i) = true) ↔
    ∀ i, i ∉ indices → (Ordered.pair i).run (Index.entry i) = true :=
  Ordered.remaining successes

end {NS}.Selection
#print axioms {NS}.Selection.successes
#print axioms {NS}.Selection.remaining
"""


EXAMPLES = ("B01_0073", "U01_0011")


def selection(names, requested):
    index = {n[1:]: i for i, n in enumerate(names)}
    require(requested and len(requested) == len(set(requested)), "empty or repeated selection")
    require(all(n in index for n in requested), "record outside the itinerary")
    return [(n, index[n]) for n in sorted(requested, key=index.__getitem__)]


def directions(rows, labels, dest):
    """Recover only the selected strings from the authenticated full archives."""
    wanted = {(k, b) for k in labels for b in ((1,) if k.startswith("T") else (0, 1))}
    terms = {}
    for path in rows:
        for k, b, mode, raw in json.loads(gzip.decompress(path.read_bytes())):
            if (k, b) not in wanted:
                continue
            require((k, b) not in terms and mode in ("plain", "tight"), "direction")
            f = dest / mode / f"{k}-{b}.tree"
            f.parent.mkdir(exist_ok=True)
            with f.open("x") as h:
                h.write(raw)
            terms[k, b] = mode, f, sum(s.startswith("p ") for s in raw.splitlines())
    require(set(terms) == wanted, "missing selected direction")
    return terms


def validate_selection():
    names = ["rB01_0073", "rT02_0008", "rU01_0011"]
    result = selection(names, ["U01_0011", "B01_0073"])
    require(result == [("B01_0073", 0), ("U01_0011", 2)], "order")
    for bad in ([], ["U01_0011"]*2, ["X01_0011"], ["B01_0073/extra"]):
        try:
            selection(names, bad)
        except ValueError:
            continue
        raise ValueError("invalid selection accepted")


def generate(dest, requested):
    validate_selection()
    dest.mkdir(parents=True, exist_ok=False)
    src = dest / "CQC"
    order = record_replay.generate(dest)
    names, _ = visit_index.identifiers(src)
    rows = selection(names, requested)
    labels = [k for k, _ in rows]
    visits = visit_index.generate(src, src)
    require(record_replay.check_hashes(src, "visits", [n+".lean" for n in visits]) == visits,
            "visit modules")
    direction_archive.prepare(src)
    order += visits + ["DirectionTable"]
    terms = directions(direction_archive.files(), labels, dest)

    def write(module, text, pinned):
        path = src / (module+".lean")
        with path.open("x") as stream:
            stream.write(text)
        if pinned:
            require(path.read_bytes() == (HERE / "CQC" / path.name).read_bytes(),
                    "changed archived proof "+module)
        order.append(module)

    write("OrderedDisk", (HERE/"CQC/OrderedDisk.lean").read_text(), True)
    for label, index in rows:
        sources = disk_pair.modules(label, terms)
        for n, code in sources.items():
            write(n, code, label in disk_pair.REPORTS)
        write(name(label), address(label, index), label in EXAMPLES)
        print("Reproduced", label, "at address", index, flush=True)
    write("SelectedDisks", subset(labels), tuple(labels) == EXAMPLES)
    require(len(set(order)) == len(order), "module names")
    return order, labels


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="new directory for regenerated Lean sources")
    p.add_argument("records", nargs="+", help="distinct record labels, for example B01_0073 U01_0011")
    p.add_argument("--generate-only", action="store_true")
    args = p.parse_args()
    dest = args.directory.resolve()
    order, labels = generate(dest, args.records)
    if args.generate_only:
        return
    cap_replay.run(dest, order, None)
    if tuple(labels) == EXAMPLES:
        modules = ["OrderedDisk", *(name(k) for k in labels), "SelectedDisks"]
        report = b"".join((dest / (k+".log")).read_bytes() for k in modules)
        require(report == (HERE / "ordered-disk-axioms.txt").read_bytes(),
                "ordered proofs differ")
        print("All ordered proofs and dependencies agree.")


if __name__ == "__main__":
    main()
