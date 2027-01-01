"""Reproduce the six cuts in Lean and check the addresses, bounds and edges.

All computations of membership are exact integer tests. These controls
cover the geometry only. The arithmetic is certified by RestoredRows.
"""
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
import argparse
import gzip
import json
import re

HERE = Path(__file__).resolve().parent
EXPECTED = "3a79e60e8d45e083bd8ad0d4f3e924434b431d640c00545f824f17cef3f27737"
SECTOR = "33318e23efa498cec4a3ed049b37764763e12a2f7fe5518ad1651ceab3bd5168"
PARTS = {
    "tip": (21500000, 22641509, 21250000, 25000000),
    "base": (0, 21500000, 20000000, 25000000),
    "center": (0, 16000000, 25000000, 50000000),
    "right": (16000000, 22641509, 25000000, 40000000),
    "upper": (16000000, 19500000, 40000000, 60000000),
    "top": (0, 16000000, 50000000, 62000000),
}


def require(ok, issue):
    if not ok:
        raise ValueError(issue)


def read_inputs(data):
    cert = HERE/"hosted/RestoredRows.lean"
    require(sha256(cert.read_bytes()).hexdigest() == EXPECTED, "hosted joint source")
    text = cert.read_text()
    literal = re.search(r"def ids : List Address := (\[[0-9,]+\])", text)[1]
    numbers = json.loads(literal)
    require(numbers == sorted(set(numbers)) and len(numbers) == 327, "address set")
    check = re.findall(r"apply step (\d+) Checked.matrix(\d+) Checked.disk(\d+)", text)
    require([tuple(map(int, row)) for row in check] == [(i, i, i) for i in numbers], "pairs")
    sector = HERE/"hosted/ClosedRows1272To1352.lean"
    require(sha256(sector.read_bytes()).hexdigest() == SECTOR, "80-row source")
    require(set(range(1272, 1352)) <= set(numbers), "full first block")
    require(sha256((data/"inputs.sha256").read_bytes()).hexdigest() ==
            "88f7405c999766c9b365189d5a4925111f2ddf453e166cfe3fb553d7b4f4c698", "inputs")
    tags = {n: h for h, n in (t.split("  ") for t in (data/"inputs.sha256").read_text().splitlines())}
    rows = []
    for tile in sorted((data/"tiles").glob("*.gz")):
        require(sha256(tile.read_bytes()).hexdigest() == tags["anc/tiles/"+tile.name], tile)
        raw = json.loads(gzip.decompress(tile.read_bytes()))
        for box, _ in raw["rectangles"]:
            require(len(box) == 4 and all(type(v) is int for v in box), box)
            rows.append(tuple(box))
    require(len(rows) == len(set(rows)) == 1753, "cover size")
    return literal, {i: rows[i] for i in numbers}


def tiles(data, part):
    a, b, c, d = part
    found = {i: box for i, box in data.items()
             if a <= box[0] < box[1] <= b and c <= box[2] < box[3] <= d}
    # The union is tested on each open face, open edge and vertex.
    def probes(k):
        v = sorted({z for rect in [*found.values(), part] for z in rect[k:k+2]})
        return [2*x for x in v]+[x+y for x, y in zip(v, v[1:])]
    for x in probes(0):
        for z in probes(2):
            require(any(2*l <= x <= 2*r and 2*u <= z <= 2*v for l,r,u,v in found.values()),
                    ("uncovered", x, z))
    require(sum((r-l)*(v-u) for l,r,u,v in found.values()) == (b-a)*(d-c), "area")
    return found


def tree(data, part):
    """Split along whole edges. Prefer the most balanced such cut."""
    @lru_cache(maxsize=None)
    def rec(ids, box):
        if len(ids) == 1:
            return ids[0] if data[ids[0]] == box else None
        options = []
        for k, op in [(0, "across"), (2, "above")]:
            for cut in sorted({data[i][k+1] for i in ids}):
                if not box[k] < cut < box[k+1]:
                    continue
                a = tuple(i for i in ids if data[i][k+1] <= cut)
                b = tuple(i for i in ids if data[i][k] >= cut)
                if len(a)+len(b) == len(ids) and a and b:
                    options.append((abs(len(a)-len(b)), op, k, cut, a, b))
        for _, op, k, cut, a, b in sorted(options):
            r, s = list(box), list(box)
            r[k+1] = s[k] = cut
            x = rec(a, tuple(r))
            if x is None:
                continue
            z = rec(b, tuple(s))
            if z is not None:
                return op, x, z, box
        return None
    return rec(tuple(data), tuple(part))


def statements(data, short=False):
    lines, used = [], set()

    def band(box):
        return "Band "+" ".join(map(str, box))

    for label, part in PARTS.items():
        group = tiles(data, part)
        require(not used.intersection(group), "row repeated")
        used.update(group)
        nodes = []

        def emit(t):
            if isinstance(t, int):
                return f"r{t}"
            op, left, right, box = t
            a, b = emit(left), emit(right)
            name = f"step{len(nodes)+1}"
            nodes.append(f"  have {name} : {band(box)} := {a}.{op} {b}")
            return name

        last = emit(tree(group, part))
        require(len(nodes) == len(group)-1, label)
        lines += ["", f"theorem {label} : {band(part)} := by"]
        for i, box in group.items():
            lines += [f"  have r{i} : {band(box)} :=",
                      f"    Band.one {i} (by decide +kernel)"]
        lines += nodes+[f"  exact {last}"]
        if short:
            break
    require(len(used) == (3 if short else 256), "geometry address count")
    return "\n".join(lines)+"\n"


def verify(data):
    literal, table = read_inputs(data)
    full = (HERE/"CQC/ReachGeometry.lean").read_text()
    require("def ids : List Address := "+literal in full, "cardinality list")
    body = statements(table)
    require(full.count(body) == 1, "altered geometric proof")
    print("Matched 327 distinct addresses, six closed bands, 256 leaves and every integer join.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=HERE.parents[1]/"checks/cover")
    args = parser.parse_args()
    verify(args.data)
