"""Regenerate the two adjoining rows together with the earlier bounded check.

By default the result gives the actual matrix and disk computations at
addresses 72, 1297 and 1298. Add --states to include the other three
rows and deduce the all-rank statement on the union of six rectangles.
"""
from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bounded_replay
import cap_replay
import direction_archive
import disk_pair
import matrix_table
import ordered_disks
import six_map
import split_word
from record_replay import require

STRIP = [(1297, "U01_0026"), (1298, "U01_0027")]


def extend(dest, states):
    """Recreate both exact input words and both directional tests per row."""
    src = dest/"CQC"
    rows = matrix_table.load(dest/"plans", src)
    picture = six_map.draw(rows)
    six_map.validate(rows, picture)
    require(six_map.MAP.read_bytes() == picture.encode(), "rectangle diagram")
    order = []

    def append(name, text=None):
        file = name+".lean"
        data = (HERE/"CQC"/file).read_bytes()
        if text is not None:
            require(data == text.encode(), "generated proof differs in "+name)
        with (src/file).open("xb") as f:
            f.write(data)
        order.append(name)

    labels = [k for index, k in STRIP]
    terms = ordered_disks.directions(direction_archive.files(), labels, dest)
    for index, k in STRIP:
        for name, text in disk_pair.modules(k, terms).items():
            append(name, text)
        append(ordered_disks.name(k), ordered_disks.address(k, index))
        for name, text in split_word.modules(rows, index, k).items():
            append(name, text)
    selection = ordered_disks.subset(labels).replace(".Selection", ".AdjacentDisks")
    append("SelectedAdjacent", selection)
    records = (HERE/"adjacent-pair-axioms.txt").read_bytes()
    if states:
        for name in ["VerifiedU01_0026", "VerifiedU01_0027", "AdjacentGap", "SixRows"]:
            append(name)
        records += (HERE/"adjacent-states-axioms.txt").read_bytes()
    return order, records


def prepare(dest, states=False, catalogue=None):
    order, expected = bounded_replay.prepare(dest, states, catalogue)
    extra, records = extend(dest, states)
    order.extend(extra)
    expected += records
    require(len(order) == len(set(order)) == (643 if states else 142), "module count")
    require(len(expected.splitlines()) == (5955 if states else 96), "declaration count")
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
