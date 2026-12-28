"""Recheck the paired-state proof sources and their dependency reports.

Run under lake env after building CQC.TrineCoherence. New object files
are built in a private temporary directory. Its library takes precedence
over the project build for the modules being checked.
"""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = (
    "TiltRatio",
    "TiltTable",
    "TrineEnergy",
    "TrinePolynomial",
    "TrineProjection",
    "TrineCurvature",
    "TrineBound",
    "TrineBasis",
    "TrineMix",
    "TrineJensen",
    "TrineChannel",
    "TrineAggregate",
    "TrineAtom",
    "TrineDirection",
    "TrineStructure",
    "TrineCost",
    "TrineChange",
    "TrineReindex",
    "TrineExperiment",
    "TrinePhysical",
    "TrineCoherence",
)
REPORT = HERE / "trine-axioms.txt"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def main():
    expected = REPORT.read_text().splitlines()
    lines = []
    done = set()
    with tempfile.TemporaryDirectory(prefix="trine-lean-", ignore_cleanup_errors=True) as tmp:
        root = Path(tmp)
        (root/"CQC").mkdir()
        env = os.environ.copy()
        paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep) if p]
        library = next((p/"CQC" for p in paths if (p/"CQC"/"CoverState.olean").is_file()), None)
        require(library, "Build CQC.TrineCoherence first.")
        # Keep CQC in a single search root. Exclude every file under test.
        for obj in library.glob("*.olean"):
            if obj.stem not in MODULES and obj.is_file():
                (root/"CQC"/obj.name).symlink_to(obj)
        env["LEAN_PATH"] = os.pathsep.join([tmp, *map(str, paths)])
        env["LEAN_NUM_THREADS"] = "1"
        for name in MODULES:
            src = HERE/"CQC"/(name+".lean")
            data = src.read_text()
            require(not re.search(
                r"\b(unsafe|sorryAx|sorry|admit|axiom|native_decide|ofReduceBool|ofReduceNat|extern|implemented_by)\b",
                data), name)
            dependencies = re.findall(r"^import CQC\.(\w+)$", data, re.M)
            for dep in dependencies:
                require(dep not in MODULES or dep in done, "module order "+dep)
                require((root/"CQC"/(dep+".olean")).is_file(), "missing import "+dep)
            out = root/"CQC"/(name+".olean")
            print("Checking", name, flush=True)
            p = subprocess.run(
                ["lean", "-j1", "-s131072", "-DElab.async=false", "-DwarningAsError=true",
                 "--root="+str(HERE), "-o", str(out), str(src)],
                cwd=HERE, env=env, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, text=True,
            )
            require(p.returncode == 0 and out.is_file(), p.stdout)
            row = p.stdout.splitlines()
            statements = re.findall(r"^#print axioms (\S+)$", data, re.M)
            require(row and len(row) == len(statements), name+" reports")
            for symbol, result in zip(statements, row):
                match = re.fullmatch(
                    r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", result)
                require(match and (match[1] == symbol or match[1].endswith("."+symbol)), result)
                if match[2]:
                    require(set(match[2].split(", ")) <=
                            {"propext", "Classical.choice", "Quot.sound"}, result)
            require(row == expected[len(lines):len(lines)+len(row)], name+" differs")
            lines.extend(row)
            done.add(name)
            print("Verified", len(row), "declarations in", name, flush=True)
        require(lines == expected and len(lines) == len(set(lines)) == 98, "full report")
        print("All 21 proof modules and 98 declarations agree.", flush=True)
    if root.exists():
        print("Temporary build cleanup incomplete at", root, file=sys.stderr)


if __name__ == "__main__":
    main()
