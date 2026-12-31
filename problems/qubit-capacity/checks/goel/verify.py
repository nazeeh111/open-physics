#!/usr/bin/env python3
"""Replay Goel's pinned proof library and check a separate operational consumer."""

import argparse
import csv
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REV = "dabaf9e2cb3fa1b5e209040a2ade4c75758ed8b5"
TOOLCHAIN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$",
    re.MULTILINE,
)


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def reports(output, expected):
    results = {}
    for match in REPORT.finditer(output):
        name, text = match.groups()
        require(name not in results, f"duplicate declaration {name}")
        axioms = set() if text is None else {item.strip() for item in text.split(",")}
        require(axioms <= STANDARD, f"{name} has extra dependencies {axioms - STANDARD}")
        results[name] = sorted(axioms)
    require(results.keys() == expected, f"wrong set of declarations {set(results) ^ expected}")
    return results


def run(root, *cmd, source=None):
    proc = subprocess.run(
        list(cmd), cwd=root, encoding="utf-8", input=source, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, check=False,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        proc.check_returncode()
    return proc.stdout


def audit_pin(root):
    require(run(root, "git", "rev-parse", "HEAD").strip() == REV, "unexpected source commit")
    dirty = run(root, "git", "status", "--porcelain", "--untracked-files=all", "--", ".")
    require(not dirty, "use an unmodified checkout of the pinned lean directory\n" + dirty)
    lean = run(root, "lake", "--no-cache", "env", "lean", "--version")
    require(TOOLCHAIN in lean, "wrong Lean compiler\n" + lean)
    print(lean.strip(), flush=True)
    print("Goel", REV, flush=True)


def prove(root, full):
    levels = ["+DepolarizingCriterion.Capacity.Examples"]
    if full:
        levels.append("+DepolarizingCriterion.Paper.Statements")
    subprocess.run(["lake", "--no-cache", "build", *levels], cwd=root, check=True)
    src = (HERE / "Operational.lean").read_text(encoding="utf-8")
    names = set(re.findall(r"^#print axioms (\S+)$", src, re.MULTILINE))
    require(len(names) == 9, "incomplete local axiom query list")
    if full:
        with (root / "CLAIM_MAP.tsv").open(encoding="utf-8", newline="") as f:
            rows = csv.DictReader(f, delimiter="\t")
            upstream = {row["lean_declaration"] for row in rows if row["comparator"] == "yes"}
        require(len(upstream) == 29, "unexpected upstream claim count")
        src = "import DepolarizingCriterion.Paper.Statements\n" + src
    else:
        upstream = {
            "DepolarizingCriterion.quadratic_criterion",
            "DepolarizingCriterion.depolarizing_capacity_pos",
            "DepolarizingCriterion.quantumCapacity_eq_zero_of_isAntidegradable",
        }
    src += "".join(f"\n#print axioms {name}" for name in sorted(upstream)) + "\n"
    output = run(root, "lake", "--no-cache", "env", "lean", "-DwarningAsError=true",
                 "--stdin", source=src)
    checked = reports(output, upstream | names)
    for name, allowed in sorted(checked.items()):
        print(f"{name}\t{', '.join(allowed)}")
    print(f"Passed {len(upstream)} upstream checks and {len(names)} local checks.")


def test_parser():
    stamp = "'D.T' depends on axioms: [propext,\n Quot.sound]\n"
    expected = {"D.T"}
    require(reports(stamp, expected)["D.T"] == ["Quot.sound", "propext"], "line wrapping")
    for bad in ["", stamp * 2, stamp.replace("Quot.sound", "sorryAx"),
                stamp.replace("propext", "Lean.ofReduceBool")]:
        try:
            reports(bad, expected)
        except RuntimeError:
            continue
        raise RuntimeError("parser accepted missing, duplicated or untrusted evidence")


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("checkout", type=Path, help="root directory of the upstream Git checkout")
    arg.add_argument("--full", action="store_true", help="also replay all 29 mapped paper claims")
    args = arg.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    root = args.checkout.resolve(strict=True) / "lean"
    test_parser()
    audit_pin(root)
    prove(root, args.full)
    audit_pin(root)


if __name__ == "__main__":
    main()
