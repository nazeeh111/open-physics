"""Check the optimal rectangle selection or extend a prepared closed proof.

Use Python 3.11 or later. No machine calculation in this driver substitutes
for a Lean proof. A build reads only the generated and published Lean sources.
"""
from hashlib import file_digest
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import disk_inventory as table
from cap_replay import check as check_cap

ORDER = ["RadialInventory", "InventoryTests", "PrivateCorners", "RadialCost",
         "ReducedTable", "AnchorCriterion", "AnchorFrontier", "AnchorSelection"]
TARGETS = ["InventoryTests", "RadialCost", "ReducedTable", "AnchorSelection"]
BASE = "099f3f99be34e2fbcafad9de4ea15543984402ff3e03b5c9968710cd8699250e"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMES = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def source(name):
    require(NAMES.fullmatch(name), "module name")
    return HERE/"CQC"/(name+".lean")


def identifiers(text):
    hits = re.findall(r"^noncomputable def ids : List Address := \[([0-9, ]+)\]$", text, re.M)
    require(len(hits) == 1, "address list")
    return [int(n) for n in hits[0].split(",")]


def reports(names, lines):
    require(len(names) == len(lines) == len(set(names)), "declaration count")
    for name, line in zip(names, lines, strict=True):
        prefix = "'"+name+"' "
        require(line.startswith(prefix), name)
        tail = line[len(prefix):]
        if tail == "does not depend on any axioms":
            continue
        match = re.fullmatch(r"depends on axioms: \[([^]]+)\]", tail)
        require(match and set(match[1].split(", ")) <= ALLOWED, name)


def check(data):
    rows = table.read(data)
    table.verify(rows)
    require(table.lean_source(rows).encode() == source("PrivateCorners").read_bytes(),
            "binary inventory")
    ids = json.loads((HERE/"radial.json").read_text())["ids"]
    joined = source("CheckedSelection").read_text()
    require(identifiers(source("AnchorSelection").read_text()) == identifiers(joined) == ids
            and len(ids) == len(set(ids)) == 599, "different selection")
    steps = re.findall(r"^  apply step (\d+) Checked\.matrix(\d+) Checked\.disk(\d+)$",
                       joined, re.M)
    require([tuple(map(int, u)) for u in steps] == [(i, i, i) for i in ids], "proof pairing")
    require(not {927, 1263}.intersection(ids), "unexpected overlap")
    names = []
    for name in ORDER:
        s = source(name).read_text()
        require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom|"
                              r"ofReduceBool|ofReduceNat|implemented_by|extern)\b", s), name)
        entries = re.findall(r"^#print axioms (\S+)$", s, re.M)
        require(entries, name)
        names.extend(entries)
    lines = (HERE/"budget-axioms.txt").read_text().splitlines()
    reports(names, lines)
    for bad in [lines[1:], lines[::-1], [lines[0].split("' ",1)[0] +
                "' depends on axioms: [sorryAx]"]+lines[1:]]:
        try:
            reports(names, bad)
        except ValueError:
            continue
        raise ValueError("accepted a damaged transcript")
    print(len(ORDER), "new modules,", len(names), "reports and 599 pairs matched.")


def install(dest):
    """The input is an unused source tree from closed_project.py --prepare."""
    require(dest.is_dir() and not dest.is_symlink(), "destination")
    dest = dest.resolve(strict=True)
    src = dest/"CQC"
    require(src.is_dir() and not src.is_symlink() and
            digest(dest/"radial-source.sha256") == BASE, "prepare the 599-row project first")
    frozen = dict((k, h) for h, k in
                  (line.split() for line in (dest/"radial-source.sha256").read_text().splitlines()))
    target = dest/"budget-source.sha256"
    require(not target.exists() and not target.is_symlink(), "existing budget")
    for n in ("RadialOptimal", "RadialLimit", "RadialClosure"):
        require((src/source(n).name).read_bytes() == source(n).read_bytes(), "closed project "+n)
    graph = {}
    seen = set()
    pending = {}
    aux = dest/"budget-cap"
    require(not aux.is_symlink(), "cap path")
    if not aux.exists():
        subprocess.run([sys.executable, "-B", str(HERE/"cap_replay.py"),
                        str(aux), "--generate-only"], cwd=HERE, check=True)
    check_cap(aux, "cap")

    def visit(n):
        if n in graph:
            return
        require(n not in seen and NAMES.fullmatch(n), "dependency cycle or invalid name")
        seen.add(n)
        f = src/(n+".lean")
        require(not f.is_symlink(), f)
        options = [p for p in (f, source(n), HERE.parent/"CQC"/f.name, aux/"CQC"/f.name)
                   if p.is_file()]
        require(options, "missing "+n)
        original = options[0]
        sha = digest(original)
        if "CQC/"+f.name in frozen:
            require(f.is_file() and sha == frozen["CQC/"+f.name], "changed base module "+n)
        if n == "ProofDisk1273":
            # The 599-address proof checks this disk in parts. The earlier
            # seven-row project has a single-file proof of the same statement.
            # Keep the prepared proof, pin both bodies, and check the interface.
            statement = "theorem disk1273 : RowChecks.disk directions (1273 : Address) = true := by"
            require(options == [f, source(n)] and
                    digest(source(n)) == "fad45169bddcfd9c0af9d3252717b7bd12ade27cd1e279a71bd3ba33842c3efe"
                    and all(statement in q.read_text().splitlines() for q in options),
                    "disk 1273 proof versions")
        else:
            require(all(digest(p) == sha for p in options[1:]), "conflict "+n)
        if not f.exists():
            pending[f] = original
        with original.open(encoding="utf-8") as stream:
            for line in stream:
                if line.startswith("import CQC."):
                    word = line.strip().split(".")
                    require(len(word) == 2, line)
                    visit(word[1])
        graph[n] = sha

    for n in TARGETS:
        visit(n)
    require(set(ORDER) <= set(graph), "missing proof")
    for f, original in pending.items():
        with f.open("xb") as out:
            out.write(original.read_bytes())
        require(digest(f) == graph[f.stem], f)
    raw = "".join(h+"  CQC/"+n+".lean\n" for n, h in sorted(graph.items()))
    require(len(graph) == 1209, "budget dependency count")
    with target.open("x", encoding="ascii") as out:
        out.write(raw)
    print(len(graph), "source files,", len(pending), "added. Manifest", digest(target))
    print("Build", " ".join("CQC."+n for n in TARGETS))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path, default=HERE.parents[1]/"checks/cover")
    options = cli.add_mutually_exclusive_group(required=True)
    options.add_argument("--check", action="store_true")
    options.add_argument("--extend", type=Path)
    args = cli.parse_args()
    check(args.data)
    if args.extend is not None:
        install(args.extend)
