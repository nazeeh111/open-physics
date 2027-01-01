"""Reconstruct the 599-row selection from the integer rectangle data.

The program checks file identities, geometry, proof references and the
reported axiom lists. Only compiling the indicated Lean modules checks
the proofs themselves. No binary proof objects are required here.
"""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import radial_project as radial
from record_replay import require

SCALE = 10**8
REFERENCE = "099f3f99be34e2fbcafad9de4ea15543984402ff3e03b5c9968710cd8699250e"
TILES = HERE.parents[1]/"checks/cover"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def boxes():
    manifest = (TILES/"inputs.sha256").read_bytes()
    require(sha256(manifest).hexdigest() ==
            "88f7405c999766c9b365189d5a4925111f2ddf453e166cfe3fb553d7b4f4c698", "manifest")
    hashes = {p: h for h, p in (s.split("  ") for s in manifest.decode().splitlines())}
    rows = []
    for f in sorted((TILES/"tiles").glob("*.gz")):
        raw = f.read_bytes()
        require(hashes["anc/tiles/"+f.name] == sha256(raw).hexdigest(), f.name)
        for box, _ in json.loads(gzip.decompress(raw))["rectangles"]:
            require(len(box) == 4 and all(type(n) is int for n in box), f.name)
            l, r, b, t = box
            require(0 <= l < r and SCALE//5 <= b < t and l < t and r*r+t*t < SCALE**2, f.name)
            rows.append(tuple(box))
    require(len(rows) == len(set(rows)) == 1753, "size")
    return rows


def geometry(rows, ids):
    require(ids == sorted(set(ids)) and len(ids) == 599, "selection")
    require(sum(i < 992 for i in ids) == 115 and ids[-481:] == list(range(1272, 1753)), "families")
    chosen = set(ids)
    missing = [(a*a+max(a, b)**2, i) for i, (a, _, b, _) in enumerate(rows) if i not in chosen]
    require(len(missing) == 1154 and min(missing) == (1282564733503297, 47), "radius")
    require(F(min(missing)[0], SCALE**2) > 2*F(141, 250)-1, "purity")
    bands = [(22641509, 40000000), (19500000, 60000000), (16000000, 68000000),
             (15000000, 78000000), (12000000, 83000000), (9000000, 88000000)]
    for _, i in missing:
        a, _, b, _ = rows[i]
        require(all(a >= l or b >= h for l, h in bands), ("band", i))
    for i, j in combinations(ids, 2):
        l, r, b, t = rows[i]
        u, v, w, z = rows[j]
        require(r <= u or v <= l or t <= w or z <= b, ("overlap", i, j))
    twice = 0
    for i in ids:
        l, r, b, t = rows[i]
        # Integrate the horizontal width to the left of x = z.
        twice += max(0, t-l)**2-max(0, t-r)**2-max(0, b-l)**2+max(0, b-r)**2
    require(twice == 2636189863484835, "area")
    area = F(twice, 2*SCALE**2) + F(1, 50)
    require(8*area > F(3, 8)*F(22, 7), "area fraction")
    print("All 481 U rows, six bands and 179,101 disjoint-interior comparisons passed.")
    print("Minimum omitted squared distance", min(missing)[0], "/ 10^16 at address 47.")
    print("Area including the central triangle", area)


def reports(sources, transcript):
    names = []
    for s in sources.values():
        names.extend(re.findall(r"^#print axioms (\S+)$", s, re.M))
    require(len(names) == len(set(names)) == len(transcript) == 28, "report count")
    for name in names:
        matches = [t for t in transcript if t.startswith("'"+name+"' ")]
        require(len(matches) == 1, name)
        tail = matches[0][len(name)+3:]
        if tail == "does not depend on any axioms":
            continue
        m = re.fullmatch(r"depends on axioms: \[([^]]+)\]", tail)
        require(m and set(m[1].split(", ")) <= ALLOWED, name)


def pairs(ids, source):
    steps = re.findall(r"^  apply step (\d+) Checked\.matrix(\d+) Checked\.disk(\d+)$",
                       source, re.M)
    require([tuple(map(int, entry)) for entry in steps] == [(i, i, i) for i in ids], "pairs")


def reject(fn, *args):
    try:
        fn(*args)
    except (ValueError, RuntimeError):
        return
    raise ValueError("accepted damaged input")


def main():
    packet = json.loads((HERE/"radial.json").read_bytes())
    ids = packet["ids"]
    require(packet["purity"] == "141/250", "threshold")
    rows = boxes()
    geometry(rows, ids)
    sources = radial.inspect()
    data = [(None, {"box": t}, None, None) for t in rows]
    require(sources == radial.release.sources(data, ids, F(141, 250)), "regeneration")
    transcript = (HERE/"selected-axioms.txt").read_text().splitlines()
    reports(sources, transcript)
    joined = sources["CheckedSelection"]
    pairs(ids, joined)
    reject(pairs, ids, joined.replace("Checked.disk0", "Checked.disk1", 1))
    reject(reports, sources, transcript[:-1])
    reject(reports, sources, [transcript[0]+" EXTRA", *transcript[1:]])
    reject(geometry, rows, ids[1:]+[ids[-1]])
    print("All five Lean sources regenerated. All 599 proof pairs and 28 reports matched.")
    print("Rejected a wrong pair, two damaged reports and a duplicate address.")
    if len(sys.argv) == 2:
        target = Path(sys.argv[1])
        require(sha256(target.read_bytes()).hexdigest() == REFERENCE, "source manifest")
        print("Matched the 13,622-module source manifest.")
    else:
        require(len(sys.argv) == 1, "optional argument is the radial source manifest")


if __name__ == "__main__":
    main()
