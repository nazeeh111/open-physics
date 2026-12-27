"""Generate the six-coefficient tests for both ends of every unrestricted rectangle."""
import argparse
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tiles import header, need, save


def generate(folder, out):
    out.mkdir(parents=True, exist_ok=True)
    modules = []
    names = set()
    other = []
    for src in sorted(folder.glob("Record[BTU][0-9][0-9].lean")):
        lines = header(src.stem, "FifthRow")
        lines.extend(["open Fifth", "", "set_option maxHeartbeats 10000000", ""])
        entries = re.findall(r"^def (r[BTU]\d\d_\d{4}) : Entry :=", src.read_text(), re.M)
        need(entries, src.name)
        for tag in entries:
            need(tag not in names, tag)
            names.add(tag)
            if tag.startswith("rU"):
                lines.extend([f"def h{tag} : {{r : Entry // r.kind = .unrestricted → twoRows r = true}} :=",
                              f"  ⟨{tag},fun _ => by decide +kernel⟩", ""])
            else:
                other.append(tag)
        if src.stem.startswith("RecordU"):
            module = src.stem.replace("Record", "Fifth")
            modules.append(module)
            save(out, module, lines)
    need(len(modules) == 11 and len(names) == 1753 and len(other) == 1272, "rectangle count")
    lines = header("TileItinerary", *modules)
    lines.extend(["open Fifth", "", "set_option maxHeartbeats 10000000", "",
                  "abbrev WithTests := {r : Entry // r.kind = .unrestricted → twoRows r = true}", "",
                  "def skip (r : Entry) (h : r.kind ≠ .unrestricted) : WithTests :=",
                  "  ⟨r,fun e => False.elim (h e)⟩", ""])
    lines.extend(f"def h{tag} := skip {tag} (by decide +kernel)" for tag in other)
    lines.append("")
    plan = (folder / "TileItinerary.lean").read_text()
    called = set()
    pieces = []
    for num, body in re.findall(r"def slab(\d+) : List Visit := \[\n(.*?)\ntheorem slab", plan, re.S):
        key = "fifth" + num
        pieces.append(key)
        chunks = []
        for row in re.findall(r"⟨\d+,\d+,\d+,\[([^]]+)\]⟩", body):
            tags = row.split(",")
            called.update(tags)
            chunks.append("  [" + ",".join("h" + tag for tag in tags) + "]")
        lines += [f"def {key} : List (List WithTests) := [", ",\n".join(chunks) + "]",
                  f"theorem {key}_eq : {key}.map (List.map Subtype.val) =",
                  f"    slab{num}.map Visit.entries := rfl", ""]
    need(len(pieces) == 21 and called == names, "altered itinerary")
    lines += ["def rowsChecked : List (List WithTests) :=", "  " + " ++\n  ".join(pieces), "",
              "theorem rowsChecked_eq : rowsChecked.map (List.map Subtype.val) =",
              "    itinerary.map Visit.entries := by",
              "  simp only [rowsChecked,itinerary,List.map_append,",
              "    " + ",\n    ".join(f"{key}_eq" for key in pieces) + "]", "",
              "theorem all_rows : ∀ s ∈ itinerary, ∀ r ∈ s.entries,",
              "    r.kind = .unrestricted → twoRows r = true := by",
              "  intro s hs r hr",
              "  have hm : s.entries ∈ itinerary.map Visit.entries := List.mem_map_of_mem hs",
              "  rw [← rowsChecked_eq] at hm",
              "  obtain ⟨row,_,he⟩ := List.mem_map.mp hm",
              "  rw [← he] at hr",
              "  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr",
              "  exact x.property", "", "#print axioms all_rows"]
    save(out, "FifthItinerary", lines)
    return [*modules, "FifthItinerary"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    print("Generated", len(generate(args.records, args.out)), "modules")
