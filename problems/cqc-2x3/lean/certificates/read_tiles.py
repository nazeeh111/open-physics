"""Read generated Lean records back without using the encoder or the slab planner."""

from collections import Counter
from hashlib import sha256
import argparse
import gzip
import json
from pathlib import Path
import re


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def load_inputs(folder):
    digest = {}
    for line in (folder.parent / "inputs.sha256").read_text().splitlines():
        key, name = line.split("  ", 1)
        if name.startswith("anc/tiles/"):
            check(name not in digest, name)
            digest[name] = key
    check(len(digest) == 26, "tile manifest")
    check({"anc/tiles/" + p.name for p in folder.glob("*.gz")} == set(digest), "tile files")
    for name in sorted(digest):
        src = folder / Path(name).name
        data = src.read_bytes()
        check(sha256(data).hexdigest() == digest[name], name)
        yield src.stem, json.loads(gzip.decompress(data))


def indices(src, kind, names):
    found = re.search(rf"def index{kind} : Fixed\.{kind}Label → Fin (\d+)\n"
                      r"((?:  \| \.[BUT]\d+ => \d+\n)+)", src)
    check(found and int(found[1]) == len(names), kind)
    tab = re.findall(r"\.(\w+) => (\d+)", found[2])
    check(tab == [(name, str(k)) for k, name in enumerate(names)], "index " + kind)
    return [label for label, _ in tab]


def words(hexcode, bits, count):
    # Each four-corner column is written with its first entry at the right.
    width = bits // 4
    check(len(hexcode) <= width * count, "excess coefficient")
    value = hexcode.zfill(width * count)
    return [int(value[i - width:i], 16) for i in range(len(value), 0, -width)]


def signed(n):
    q, r = divmod(n, 2)
    check(q or not r, "negative zero in trial")
    return -q if r else q


def matrix(n):
    top, a = divmod(n, 2**42)
    high, b = divmod(top, 2**42)
    sign, d = divmod(high, 2**42)
    check(sign in (0, 1) and (b or not sign), "invalid sign")
    check(a*d >= b*b, "indefinite weight")
    return a, -b if sign else b, d


def decode(k, labels, active, raw, params):
    size = dict(B=54, U=47, T=24)[k]
    rest = words(params, 64, 4*size)
    bank = words(raw, 64 if k == "B" else 128, (8 if k == "B" else 4)*len(labels))
    check(len(set(active)) == len(active) and set(active) <= set(labels), "unknown atom")
    corners = []
    for i in range(4):
        if k == "B":
            row = dict(zip(labels, zip(bank[i::8], bank[i+4::8])))
        else:
            row = dict(zip(labels, map(matrix, bank[i::4])))
        for name in set(labels) - set(active):
            check(not any(row[name]), "nonzero inactive atom")
        entry = [n for name in active for n in row[name]]
        corners.append(entry + list(map(signed, rest[i::4])))
    return corners


RECORD = re.compile(
    r"def (r\w+) : Entry :=\s+⟨⟨(\d+,\d+,\d+,\d+)⟩,\.(\w+),"
    r"\s+0x([0-9a-f]+),\s+0x([0-9a-f]+),by decide \+kernel,by decide \+kernel⟩"
)


def parse_slabs(text, lookup):
    slabs = []
    for a, b, c, body in re.findall(r"⟨(\d+),\s*(\d+),\s*(\d+),\s*\[([^]]*)\]⟩", text):
        if lookup is None:
            values = [tuple(map(int, item.split(","))) for item in re.findall(r"⟨([^⟩]+)⟩", body)]
        else:
            values = [lookup[name.strip()] for name in body.split(",")]
        check(values and all(len(v) == 4 for v in values), "empty or malformed slab")
        slabs.append((int(a), int(b), int(c), values))
    return slabs


def read(folder, out, lean):
    source = (out / "TileIndex.lean").read_bytes()
    check(source == (lean / "TileIndex.lean").read_bytes(), "index drift")
    bounded = indices(source.decode(), "Bounded", ["B%02d" % i for i in range(1, 45)])
    free = indices(source.decode(), "Free",
                   ["T%02d" % i for i in range(1, 10)] + ["U%02d" % i for i in range(1, 25)])
    lookup = {}
    counts = Counter()
    fields = Counter()
    inputs = Counter()
    for tag, obj in load_inputs(folder):
        k = tag[0]
        check(obj["kind"] == k, tag)
        labels = bounded if k == "B" else free
        data = (out / ("Record" + tag + ".lean")).read_text()
        matches = RECORD.findall(data)
        check(len(matches) == data.count(" : Entry :=") == len(obj["rectangles"]), tag)
        for index, ((name, rect, kind, raw, params), (box, vertices)) in enumerate(
                zip(matches, obj["rectangles"]), 1):
            check(name == "r%s_%04d" % (tag, index) and name not in lookup, name)
            check(kind == dict(B="bounded", T="tail", U="unrestricted")[k], name)
            actual = tuple(map(int, rect.split(",")))
            check(actual == tuple(box), name + " bounds")
            a, b, c, d = actual
            check(0 <= a < b and 0 < c < d and b*b+d*d < 10**16 and (a or k != "B"), name)
            lookup[name] = actual
            values = decode(k, labels, obj["atoms"], raw, params)
            check(values == vertices, name + " coefficients")
            check(all(type(t) is int for v in vertices for t in v), name + " integer inputs")
            counts[k] += 1
            fields[k] += 4*len(obj["atoms"])*(2 if k == "B" else 1)
            inputs[k] += sum(map(len, vertices))
    check(counts == Counter(B=992, U=481, T=280), "rectangle counts")
    check(len(set(lookup.values())) == len(lookup), "duplicate extent")
    slabs = parse_slabs((out / "TileItinerary.lean").read_text(), lookup)
    original = parse_slabs((lean / "CoverData.lean").read_text(), None)
    check(len(slabs) == 250 and slabs == original, "different slab lists")
    visits = [b for _, _, _, row in slabs for b in row]
    check(len(visits) == 5421 and set(visits) == set(lookup.values()), "coverage")
    for k in "BTU":
        print(k, counts[k], "rectangles,", fields[k], "active weights,", inputs[k], "scalar inputs")
    print("Matched", sum(inputs.values()), "coefficients at", 4*len(lookup), "vertices")
    print("Matched", len(lookup), "rectangles,", len(slabs), "slabs and", len(visits), "visits")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tiles", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lean", type=Path, default=Path(__file__).resolve().parents[1] / "CQC")
    args = parser.parse_args()
    read(args.tiles, args.out, args.lean)


if __name__ == "__main__":
    main()
