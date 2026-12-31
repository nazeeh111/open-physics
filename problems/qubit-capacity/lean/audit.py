"""Check the line-by-line axiom report made by Acceptance.lean, including names."""
import argparse
from pathlib import Path
import re
from collections import Counter

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(path):
    report = path.read_text()
    expected = re.findall(r"^#print axioms (\S+)$", (HERE/"Acceptance.lean").read_text(), re.M)
    parsed = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                        r"does not depend on any axioms)\s*$", report, re.M)
    if not expected or len(set(expected)) != len(expected):
        raise ValueError("missing or duplicate declaration in Acceptance.lean")
    if Counter(expected) != Counter(name for name, _ in parsed):
        raise ValueError("the report does not match the declarations in Acceptance.lean")
    if re.search(r"\b(?:error|warning|sorryAx|native_decide)\b", report):
        raise ValueError("diagnostic or unapproved dependency")
    seen = set()
    for name, line in parsed:
        deps = {s.strip() for s in line.split(",") if s.strip()}
        if deps - ALLOWED:
            raise ValueError(f"{name} has unapproved dependencies {deps-ALLOWED!r}")
        seen.update(deps)
    print("Checked", len(parsed), "declarations with dependencies", sorted(seen))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", nargs="?", type=Path, default=HERE/"axioms.txt")
    check(parser.parse_args().report)
