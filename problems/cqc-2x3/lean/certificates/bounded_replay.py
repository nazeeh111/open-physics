"""Rebuild the joint check at address 72 or the consequence for four rectangles.

The default run proves both numerical equalities for B01_0073. With
--states we also check the earlier three entries and all 77 comparisons,
then deduce the entropy statements. Source generation proves no Boolean.
"""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import direction_archive
import disk_pair
import interval_replay
import matrix_table
import ordered_disks
import run_table
import split_word
from record_replay import require


def prepare(dest, states=False, catalogue=None):
    require(catalogue is None or states, "--catalogue needs --states")
    if states:
        order, expected = interval_replay.prepare(dest, 1272, 1274, False, True, catalogue)
    else:
        order = run_table.generate(dest)
        expected = ((HERE/"rectangle-frame-axioms.txt").read_bytes() +
                    (HERE/"matrix-index-axioms.txt").read_bytes() + run_table.reports())
    src = dest/"CQC"
    rows = matrix_table.load(dest/"plans", src)
    label, index = "B01_0073", 72
    require(rows[index][0] == "r"+label, "archive order")

    def append(name, regenerated=None):
        file = name+".lean"
        published = (HERE/"CQC"/file).read_bytes()
        if regenerated is not None:
            require(published == regenerated.encode(), "regeneration mismatch "+name)
        require(name not in order and not (src/file).exists(), "duplicate "+name)
        with (src/file).open("xb") as f:
            f.write(published)
        order.append(name)

    # The order and both precision flags come from the full disk archive.
    append("OrderedDisk")
    terms = ordered_disks.directions(direction_archive.files(), [label], dest)
    for name, text in disk_pair.modules(label, terms).items():
        append(name, text)
    append(ordered_disks.name(label), ordered_disks.address(label, index))
    parts = (HERE/"ordered-disk-axioms.txt").read_bytes().splitlines(keepends=True)
    require(len(parts) == 12 and b".AtB01_0073.success'" in parts[6], "ordered reports")
    expected += b"".join(parts[:4]) + (HERE/"disk-b01-0073-axioms.txt").read_bytes()
    expected += b"".join(parts[4:7])

    for name, text in split_word.modules(rows, index, label).items():
        append(name, text)
    expected += (HERE/"bounded-pair-axioms.txt").read_bytes()
    if states:
        for name in ("UniformInformation", "BoundedRegion", "ClosedSampleB", "BoundedGap", "FourRows"):
            append(name)
        expected += (HERE/"bounded-states-axioms.txt").read_bytes()
    require(len(order) == len(set(order)) == (618 if states else 121), "module count")
    return order, expected


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="new directory for Lean proofs")
    p.add_argument("--states", action="store_true", help="also prove the information bounds")
    p.add_argument("--catalogue", type=Path, help="reuse digest-checked comparison sources")
    p.add_argument("--generate-only", action="store_true", help="prepare sources without compiling")
    args = p.parse_args()
    catalogue = args.catalogue.resolve() if args.catalogue is not None else None
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    order, expected = prepare(dest, args.states, catalogue)
    print("Prepared", len(order), "sources and", len(expected.splitlines()),
          "expected reports. Compilation is separate.", flush=True)
    if args.generate_only:
        return
    cap_replay.run(dest, order, None)
    require((dest/"reports.txt").read_bytes() == expected, "dependency report changed")
    print("All requested proofs and reports agree.")


if __name__ == "__main__":
    main()
