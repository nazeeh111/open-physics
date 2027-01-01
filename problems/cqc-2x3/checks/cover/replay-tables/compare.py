"""Check saved replay tables against the published inputs, or check a new replay.

This checks the transcript. Use ledger.py to run the interval arithmetic.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import domain

PIN = "988394bb4d439b0aabbc0d801f2b2c2801dd58eed0a8e387f157eb2c320202b8"
MANIFEST = "88f7405c999766c9b365189d5a4925111f2ddf453e166cfe3fb553d7b4f4c698"


def require(test, why):
    if not test:
        raise ValueError(why)


def digest(path):
    require(path.is_file() and not path.is_symlink(), path)
    return sha256(path.read_bytes()).hexdigest()


def compare(folder):
    manifest = ROOT/"inputs.sha256"
    require(digest(manifest) == MANIFEST, "cover revision")
    tags = {n: h for h, n in (line.split("  ") for line in manifest.read_text().splitlines())}
    summary = folder/"summary.json"
    require(digest(summary) == PIN, "different summary")
    result = json.loads(summary.read_bytes())
    require(digest(ROOT.parents[1]/"paper/arxiv/cover.tar.gz") == result["archive"], "archive")
    tables = result["tables"]
    require({f.name for f in folder.glob("*.tsv")} == tables.keys(), "table names")
    count = Counter()
    total = Counter()
    boxes = []
    for name, expected in tables.items():
        path = folder/name
        raw = ROOT/"tiles"/(path.stem+".gz")
        require(digest(raw) == tags["anc/tiles/"+raw.name], raw)
        target = json.loads(gzip.decompress(raw.read_bytes()))["rectangles"]
        require(digest(path) == expected, path)
        lines = path.read_text(encoding="ascii").splitlines()
        for j, (line, (bounds, _)) in enumerate(zip(lines[1:], target, strict=True), 1):
            row, *fields = line.split("\t")
            require(row == f"{path.stem}-{j}", row)
            x, y, z, w, leaves, nodes, depth, intervals = map(int, fields)
            require(bounds == [x, y, z, w], ("coordinates", row))
            require(nodes == 2*leaves-1 and 0 <= depth < leaves <= 2**depth, ("tree", row))
            require(intervals > 0, ("empty search", row))
            boxes.append(tuple(bounds))
            count[row[0], "rows"] += 1
            count[row[0], "leaves"] += leaves
            count[row[0], "visits"] += intervals
            total.update(rows=1, leaves=leaves, nodes=nodes, visits=intervals)
    require(len(set(boxes)) == len(boxes) == result["rectangles"] == 1753, "rectangle count")
    require({t: [count[t, c] for c in ("rows", "leaves", "visits")] for t in "BTU"} ==
            result["totals"], "group totals")
    require(total == dict(rows=1753, leaves=5600, nodes=9447, visits=2040560), "aggregate")
    bands = domain.sweep(boxes)
    require(len(bands) == result["slabs"] == 250, "slabs")
    require(sum(item[3] == "secant" for item in bands) == result["secants"] == 129, "secants")
    print("All 26 tables agree with the cover inputs and the recorded replay.")
    print("1,753 rectangles, 5,600 leaves, 9,447 nodes, 2,040,560 disk visits.")
    print("The coverage check passed on all 250 strips, including the 129 secant cases.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", nargs="?", type=Path, default=HERE/"results")
    compare(parser.parse_args().folder.resolve())
