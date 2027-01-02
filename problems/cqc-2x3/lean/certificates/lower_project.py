"""Check or install the lower-set proofs on the fixed 734-row Lean project.

All numerical sources are taken from an existing clean preparation. This
script never substitutes a different body for a named theorem. The optional
source check uses only Python 3.11+ and the standard library.
"""
from pathlib import Path
from hashlib import file_digest
import json
import re
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from budget_project import reports, identifiers, require

ORDER = ["AnchorPath", "AnchorAdvance", "LowerFamilies", "LowerBarriers",
         "LowerFeasible", "FullStaircase", "SharedMinimum", "SharedPrice"]
DEPENDENCIES = ["AnchorCriterion", "RadialInventory", "PrivateCorners"]
ADD = DEPENDENCIES + ORDER
PIN = "781f1f26923eb9c966ee88adbb09fd1accfad7f64f7e96af3d42ddd29fe47a17"
PROOF = HERE/"extended/CQC/ExpandedRows.lean"


def digest(p):
    with p.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def source(name):
    return HERE/"CQC"/(name+".lean")


def read_pairs(data, key):
    hit = re.search("def "+key+r" : List \(ℕ × ℕ\) :=\s*\[([0-9(),\s]+)\]", data)
    require(hit, key)
    return [(int(x), int(z)) for x, z in re.findall(r"\((\d+),(\d+)\)", hit[1])]


def sweep(table, ids):
    """Compute the lower region independently from horizontal intervals."""
    active = [table[i] for i in ids]
    levels = sorted({z for _, _, l, h in table for z in (l, h)})
    require(len(levels) == 251 and levels[0] == 20000000 and levels[-1] == 99950000, "levels")
    gaps = [(0, levels[-1])]
    for l, h in zip(levels, levels[1:]):
        end = 0
        for a, r in sorted((a, r) for a, r, b, t in active if b <= l and t >= h):
            if a > end:
                break
            end = max(end, r)
        if end < h:
            gaps.append((end, max(l, end)))
    points = []
    for x, z in sorted(gaps):
        if not points or z < points[-1][1]:
            points.append((x, z))
    maxima = [(a, b) for (_, b), (a, _) in zip(points, points[1:])]
    if points[-1][0] < points[-1][1]:
        maxima.append((points[-1][1], points[-1][1]))
    require(all(0 < a <= b and a*a+b*b < 10**16 for a, b in maxima), "ordered maxima")
    return points, maxima


def check():
    import csv
    table = []
    with (HERE/"reach/reach.csv").open() as f:
        for i, row in enumerate(csv.DictReader(f)):
            require(int(row["index"]) == i, i)
            table.append(tuple(int(row[n]) for n in ("left", "right", "bottom", "top")))
    require(len(table) == 1753, "catalogue length")
    joined = PROOF.read_text()
    ids = json.loads((HERE/"extended/radial.json").read_bytes())["ids"]
    names = []
    for n in ORDER:
        text = source(n).read_text()
        require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom|"
                              r"ofReduceBool|ofReduceNat|implemented_by|extern)\b", text), n)
        proof_names = re.findall(r"^#print axioms (\S+)$", text, re.M)
        require(proof_names, n)
        names.extend(proof_names)
    reports(names, (HERE/"lower-axioms.txt").read_text().splitlines())
    replay = (HERE/"lower-replay.txt").read_text()
    require(re.findall(r"^Replayed CQC\.(\w+) ", replay, re.M) == ORDER, "replay order")
    matches = re.findall(r"^Passed (\d+) modules with (\d+) replayed, 0 repeated and "
                         r"0 excluded declarations\.$", replay, re.M)
    require(matches == [("2","25"),("3","46"),("1","20"),("2","19")], "replay counts")
    advance = source("AnchorAdvance").read_text()
    require(identifiers(advance) == identifiers(joined) == ids == sorted(set(ids))
            and len(ids) == 734, "paired list")
    pairs = re.findall(r"^  apply step (\d+) Checked\.matrix(\d+) Checked\.disk(\d+)$",
                       joined, re.M)
    require([tuple(map(int, p)) for p in pairs] == [(i, i, i) for i in ids], "pairing")
    full, caps = sweep(table, range(1753))
    require(len(full) == len(caps) == 48 and full[0] == (0, 99950000), "axis")
    require(full[1:][::-1] == read_pairs(source("LowerBarriers").read_text(), "barriers"),
            "full obstructions")
    require(caps == read_pairs(source("FullStaircase").read_text(), "caps"), "upper corners")
    require(all(any(min(r, t) <= x and t <= z for x, z in caps) for _, r, _, t in table),
            "uncovered upper corner")
    lower, limits = sweep(table, ids)
    require(limits == read_pairs(advance, "limits") and len(limits) == 13, "thirteen bounds")
    addresses = [993] + list(map(int, re.search(
        r"def rest : List Address :=\s*\[([0-9,]+)\]", advance)[1].split(",")))
    require([(table[i][0], max(table[i][0], table[i][2])) for i in addresses] == lower
            and set(ids).isdisjoint(addresses), "omitted corners")
    for steps, expected in [(limits, 585), (caps, 1753)]:
        needed = {j for j, (x, _, z, _) in enumerate(table)
                  if any(x < a and max(x, z) < b for a, b in steps)}
        require(len(needed) == expected, ("joint cost", len(needed)))
        if expected == 585:
            require(needed <= set(ids), "addresses for thirteen simultaneous tests")
    print("The 13 tests need 585 distinct rectangles, and the full staircase needs 1,753.")
    print(len(ORDER), "modules and", len(names), "theorem reports matched.")
    print("Reconstructed 13 maximal pairs from 734 rows and 48 from the full list.")


def install(dest):
    require(dest.is_dir() and not dest.is_symlink(), "destination")
    dest = dest.resolve(strict=True)
    d = dest/"CQC"
    base = dest/"expanded-source.sha256"
    manifest = dest/"lower-source.sha256"
    require(d.is_dir() and not d.is_symlink() and not base.is_symlink() and
            digest(base) == PIN, "use a clean 734-row source preparation")
    require(not manifest.exists() and not manifest.is_symlink(), "already extended")
    frozen = dict((k, h) for h, k in (line.split() for line in base.read_text().splitlines()))
    require(len(frozen) == 19278, "base graph")
    for name, h in frozen.items():
        f = dest/name
        require(f.is_file() and not f.is_symlink() and digest(f) == h, name)
    for n in ADD:
        key = "CQC/"+n+".lean"
        f = dest/key
        require(key not in frozen and not f.exists() and not f.is_symlink(), key)
        frozen[key] = digest(source(n))
    for n in ADD:
        for dep in re.findall(r"^import CQC\.(\w+)$", source(n).read_text(), re.M):
            require("CQC/"+dep+".lean" in frozen, (n, dep))
    for n in ADD:
        name = "CQC/"+n+".lean"
        f = dest/name
        with f.open("xb") as stream:
            stream.write(source(n).read_bytes())
        require(digest(f) == frozen[name], name)
    raw = "".join(h+"  "+n+"\n" for n, h in sorted(frozen.items()))
    with manifest.open("xb") as stream:
        stream.write(raw.encode("ascii"))
    print(len(frozen), "sources in the two graphs.", digest(manifest))
    print("Build CQC.SharedPrice and CQC.ExpandedRelease.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    op = cli.add_mutually_exclusive_group(required=True)
    op.add_argument("--check", action="store_true")
    op.add_argument("--extend", type=Path, help="a fresh expanded_project.py --prepare tree")
    args = cli.parse_args()
    check()
    if args.extend is not None:
        install(args.extend)
