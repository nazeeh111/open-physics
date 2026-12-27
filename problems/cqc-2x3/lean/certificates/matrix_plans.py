"""Unpack and check the proposed matrix subdivisions.

The default checks the two integer interval tests for every resulting leaf.
The --extract-only option checks the format, geometry and pivot permutations
without performing interval arithmetic. Neither mode runs the Lean kernel.
"""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import matrix_guides as guides
import matrix_reference as ref
from matrix_replay import render
from matrix_refine import check_subdivision
from record_replay import require


def unique(items):
    out = dict(items)
    require(len(out) == len(items), "duplicate key")
    return out


def unpack(files, dest, original=None):
    folder = guides.COVER
    guides.validate_inputs(folder)
    dest.mkdir(parents=True, exist_ok=False)
    groups = []
    total = count = additions = changed = 0
    requested = set()
    for f in sorted((folder/"tiles").glob("*.gz")):
        group = f.stem
        groups.append(group)
        rows = guides.grams.read_file(f)["rectangles"]
        for start in range(0, len(rows), 16):
            file = f"{group}.{start+1}.json"
            requested.add(file)
            obj = files[file]
            entries = obj["entries"]
            extra = obj["splits"]
            names = [f"r{group}_{j:04d}" for j in range(start+1, min(start+16, len(rows))+1)]
            require(set(entries) == set(names) and extra.keys() <= entries.keys(), file)
            if original:
                raw = (original/file).read_bytes()
                require(sha256(raw).hexdigest() == obj["source"], file+" source digest")
                initial = json.loads(raw, object_pairs_hook=unique)["entries"]
                require(initial.keys() == entries.keys(), file+" source records")
            for index, name in enumerate(names, start):
                entry = entries[name]
                require(entry["box"] == rows[index][0], name+" mismatched box")
                require(type(entry["terms"]) is list and len(entry["terms"]) == 4,
                        name+" missing series lengths")
                render(name, entry, entry["terms"])
                more = len(extra.get(name, []))
                require(more < entry["leaves"], name+" split count")
                if original:
                    before = initial[name]
                    require(before["box"] == entry["box"], name+" changed rectangle")
                    check_subdivision(before["tree"], entry["tree"])
                    require(before["leaves"]+more == entry["leaves"], name+" lost leaf")
                total += 1
                count += entry["leaves"]
                additions += more
                changed += int(more > 0)
            with (dest/file).open("x") as out:
                json.dump(obj, out, sort_keys=True, separators=(",", ":"))
                out.write("\n")
    require(set(files) == requested and len(files) == 125, "guide file list")
    require(len(groups) == 26 and total == 1753 and count-additions == 5600, "input count")
    print(f"Recovered {total} records in {len(groups)} groups. "
          f"{changed} records have additional subdivisions. "
          f"Together they use {count} leaves.", flush=True)
    return groups


def verify_all(dest, groups):
    """Check the arithmetic with exactly the lengths carried by the archive."""
    cover = guides.COVER
    heads = guides.data_headers(cover)
    total = leaves = 0
    for group in groups:
        rows, keys = ref.rows(cover, group, heads)
        minimum = None
        for index, row in enumerate(rows):
            if index % 16 == 0:
                src = dest/f"{group}.{index+1}.json"
                entries = json.loads(src.read_text(), object_pairs_hook=unique)["entries"]
            name = f"r{group}_{index+1:04d}"
            entry = entries[name]
            n, bound = ref.verify(name, row, keys, entry, tuple(entry["terms"]))
            minimum = bound if minimum is None else min(minimum, bound)
            total += 1
            leaves += n
        print(f"{group}  {total} records, {leaves} leaves, "
              f"group minimum pivot numerator {minimum}", flush=True)
    require(total == 1753, "missing entry")
    print(f"Checked {total} records and {18*leaves} interval control matrices.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new directory for the proposed inputs")
    parser.add_argument("--original", type=Path, help="also compare to matrix_guides.py output")
    parser.add_argument("--extract-only", action="store_true")
    args = parser.parse_args()
    with gzip.open(HERE/"matrix-plans.json.gz", "rt") as src:
        files = json.load(src, object_pairs_hook=unique)
    groups = unpack(files, args.destination, args.original)
    if not args.extract_only:
        verify_all(args.destination, groups)


if __name__ == "__main__":
    main()
