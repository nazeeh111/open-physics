"""Attach kernel proofs of the affine or additional cost tests to the concrete itinerary."""
import argparse
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tiles import header, need, save


def generate(folder, out, *, costs=False, frame=False):
    out.mkdir(parents=True, exist_ok=True)
    need(not (costs and frame), "one group at a time")
    if frame:
        settings = ("Frame", "f", "frame", "MatrixWeights", "matrixRows")
    elif costs:
        settings = ("Cost", "q", "extra", "LastTests", "costRows")
    else:
        settings = ("Affine", "a", "corners", "CornerTable", "certified")
    group, prefix, predicate, proof, index = settings
    sparse = costs or frame
    groups = []
    known = set()
    for src in sorted(folder.glob("Record[BTU][0-9][0-9].lean")):
        name = src.stem.replace("Record", group)
        lines = header(src.stem, proof)
        if sparse:
            lines.extend(["set_option maxHeartbeats 15000000", "set_option maxRecDepth 32768", ""])
        entries = re.findall(r"^def (r[BTU]\d\d_\d{4}) : Entry :=", src.read_text(), re.M)
        need(entries, src.name)
        for tag in entries:
            need(tag not in known, tag)
            known.add(tag)
            lines += [f"def {prefix}{tag} : {{r : Entry // {predicate} r = true}} :=",
                      f"  ⟨{tag},by decide +kernel⟩", ""]
        if not sparse or not src.stem.startswith("RecordB"):
            groups.append(name)
            save(out, name, lines)
    need(len(groups) == (15 if sparse else 26) and len(known) == 1753, "missing entry")
    lines = header("TileItinerary", *groups)
    if sparse:
        lines.extend(f"def {prefix}{tag} : {{r : Entry // {predicate} r = true}} := ⟨{tag},rfl⟩"
                     for tag in sorted(known) if tag.startswith("rB"))
        lines.append("")
    plan = (folder / "TileItinerary.lean").read_text()
    used = set()
    pieces = []
    for num, body in re.findall(r"def slab(\d+) : List Visit := \[\n(.*?)\ntheorem slab", plan, re.S):
        key = index + num
        pieces.append(key)
        chunks = []
        for row in re.findall(r"⟨\d+,\d+,\d+,\[([^]]+)\]⟩", body):
            tags = row.split(",")
            used.update(tags)
            chunks.append("  [" + ",".join(prefix + tag for tag in tags) + "]")
        lines += [f"def {key} : List (List {{r : Entry // {predicate} r = true}}) := [",
                  ",\n".join(chunks) + "]",
                  f"theorem {key}_eq : {key}.map (List.map Subtype.val) =",
                  f"    slab{num}.map Visit.entries := rfl", ""]
    need(len(pieces) == 21 and used == known, "altered route")
    lines += [f"def {index} : List (List {{r : Entry // {predicate} r = true}}) :=",
              "  " + " ++\n  ".join(pieces), "",
              f"theorem {index}_eq : {index}.map (List.map Subtype.val) =",
              "    itinerary.map Visit.entries := by",
              f"  simp only [{index},itinerary,List.map_append,",
              "    " + ",\n    ".join(f"{key}_eq" for key in pieces) + "]", "",
              f"theorem all_{predicate} : ∀ s ∈ itinerary, ∀ r ∈ s.entries, {predicate} r = true := by",
              "  intro s hs r hr",
              "  have hm : s.entries ∈ itinerary.map Visit.entries := List.mem_map_of_mem hs",
              f"  rw [← {index}_eq] at hm",
              "  obtain ⟨row,_,he⟩ := List.mem_map.mp hm",
              "  rw [← he] at hr",
              "  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr",
              "  exact x.property", "",
              f"#print axioms all_{predicate}"]
    target = group + "Itinerary"
    save(out, target, lines)
    return [*groups, target]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--costs", action="store_true")
    parser.add_argument("--frame", action="store_true")
    args = parser.parse_args()
    print("Generated", len(generate(args.records, args.out, costs=args.costs, frame=args.frame)), "modules")
