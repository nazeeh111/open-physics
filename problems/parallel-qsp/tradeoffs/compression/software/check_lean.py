"""Compile the finite algebra with Lean 4.19.0 and audit the public theorems.

Run with Lean on PATH and the project's mathlib environment on LEAN_PATH.
Inside a matching Lake project, use lake env python3 -BSO /path/to/check_lean.py.
"""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import re

SOURCE = Path(__file__).resolve().parents[1] / "lean" / "EffectiveScalar.lean"
NAMES = (
    "finalGap",
    "twoGroups",
    "sortedRows",
    "twoLevelLower",
    "twoLevelAttained",
    "twoLevelIdentity",
)
PREFIX = "Tradeoffs.EffectiveScalar."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    version = run(["lean", "--version"], capture_output=True, check=True, text=True)
    if not re.search(r"version 4\.19\.0\b", version.stdout):
        raise RuntimeError("Expected Lean 4.19.0")
    print(version.stdout.strip(), flush=True)
    source = SOURCE.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern)\b", source):
        raise ValueError("unsupported declaration or tactic")
    if tuple(re.findall(r"^theorem\s+(\w+)", source, re.MULTILINE)) != NAMES:
        raise ValueError("the theorem list has changed")
    suffix = "".join(f"#print axioms {PREFIX}{n}\n" for n in NAMES)
    with TemporaryDirectory(prefix="effective-rows-") as tmp:
        f = Path(tmp) / "Audit.lean"
        f.write_text(source + "\n" + suffix, encoding="utf-8")
        task = run(["lean", "-j1", str(f)], capture_output=True, text=True)
    print(task.stdout, end="")
    if task.returncode or task.stderr or "warning:" in task.stdout:
        raise RuntimeError(task.stderr or "Lean did not finish cleanly")
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", task.stdout)
    if [name for name, _ in reports] != [PREFIX + n for n in NAMES]:
        raise ValueError("missing axiom report")
    for name, raw in reports:
        if set(raw.split(", ")) - ALLOWED:
            raise ValueError(("unexpected dependencies", name, raw))
    print("Checked six public theorem reports.")


if __name__ == "__main__":
    main()
