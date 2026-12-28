"""Rebuild the tail row at 1023 together with the previous six-row run.

With --states, deduce the bound for all density operators in the seven
closed rectangles. The other addresses remain explicit hypotheses in
the equivalence for the full table.
"""
from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import direction_archive
import disk_pair
import matrix_replay
import matrix_table
import ordered_disks
import six_replay
import split_tail
import split_word
import tail_map
from record_replay import require

INDEX = 1023
LABEL = "T02_0008"


def restore(dest):
    """Regenerate the actual matrix plan, direction text and joining proofs."""
    rows = matrix_table.load(dest/"plans", dest/"CQC")
    name, entry = rows[INDEX]
    require(name == "r"+LABEL and entry["leaves"] == 1, "tail address")
    require(entry["box"] == [0, 3642342, 92810368, 93184229], "tail rectangle")
    out = {"MatrixT02At0008": matrix_replay.render(name, entry, entry["terms"])}
    # The existing address proof contains eighteen pivot schedules.
    address = (HERE/"CQC/AddressT02At0008.lean").read_text()
    low, high = map(matrix_table.word, entry["tree"])
    for line in [f"def address : Fin 1753 := {INDEX}", f"def lowWord : ℕ := {low}",
                 f"def highWord : ℕ := {high}",
                 "def packed : Input := ⟨"+",".join(map(str, entry["terms"]))+
                 ",.leaf lowWord highWord⟩"]:
        require(address.splitlines().count(line) == 1, "packed entry")
    out["AddressT02At0008"] = address
    terms = ordered_disks.directions(direction_archive.files(), [LABEL], dest)
    mode, _, count = terms[LABEL, 1]
    require(mode == "tight" and count == 26, "reverse direction")
    pair = disk_pair.modules(LABEL, terms)
    root = "DiskPair"+LABEL
    require(list(pair) == [root+"Back", root], "one direction")
    out.update(split_tail.checkpoint(pair[root+"Back"]))
    out[root] = pair[root]
    out[ordered_disks.name(LABEL)] = ordered_disks.address(LABEL, INDEX)
    out["Twin"+LABEL] = split_word.twin(LABEL)
    return out


def extend(dest, states):
    src = dest/"CQC"
    modules = restore(dest)
    reports = (HERE/"ordered-rows-axioms.txt").read_bytes().splitlines(keepends=True)[:8]
    require(len(reports) == 8 and all(b"T02_0008" in r for r in reports), "matrix reports")
    expected = b"".join(reports)+(HERE/"tail-pair-axioms.txt").read_bytes()
    if states:
        for name in ["TailRegion", "ClosedSampleT", "SevenRows"]:
            modules[name] = (HERE/"CQC"/(name+".lean")).read_text()
        expected += (HERE/"tail-states-axioms.txt").read_bytes()
    for name, text in modules.items():
        file = name+".lean"
        require((HERE/"CQC"/file).read_bytes() == text.encode(), "proof differs in "+name)
        with (src/file).open("xb") as f:
            f.write(text.encode())
    require(len(modules) == (23 if states else 20), "tail module count")
    require(len(expected.splitlines()) == (39 if states else 32), "tail declarations")
    return list(modules), expected


def prepare(dest, states=False, catalogue=None):
    order, expected = six_replay.prepare(dest, states, catalogue)
    extra, records = extend(dest, states)
    box, leaves = tail_map.inputs(dest)
    svg = tail_map.draw(box, leaves)
    tail_map.validate(svg, box, leaves)
    require(tail_map.MAP.read_bytes() == svg.encode(), "tail figure")
    order.extend(extra)
    expected += records
    require(len(order) == len(set(order)) == (666 if states else 162), "module count")
    require(len(expected.splitlines()) == (5994 if states else 128), "declaration count")
    return order, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory")
    parser.add_argument("--states", action="store_true", help="include the physical theorem")
    parser.add_argument("--catalogue", type=Path, help="reuse verified sources with --states")
    parser.add_argument("--generate-only", action="store_true", help="prepare, without compiling")
    args = parser.parse_args()
    dest = args.directory.resolve()
    catalogue = args.catalogue.resolve() if args.catalogue else None
    dest.mkdir(parents=True, exist_ok=False)
    order, expected = prepare(dest, args.states, catalogue)
    print("Prepared", len(order), "modules and", len(expected.splitlines()),
          "expected reports. Compilation is separate.", flush=True)
    if not args.generate_only:
        cap_replay.run(dest, order, None)
        require((dest/"reports.txt").read_bytes() == expected, "dependency report changed")
        print("All requested declarations and their dependencies agree.")


if __name__ == "__main__":
    main()
