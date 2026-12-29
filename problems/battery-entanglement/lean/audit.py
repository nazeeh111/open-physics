"""Require each public theorem to have a matching, clean Lean axiom report."""

from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
sources = sorted(path for path in root.glob("*.lean") if path.name != "Acceptance.lean")
expected = {
    "InitialPower." + name
    for path in sources
    for name in re.findall(r"^theorem (\S+)", path.read_text(), re.MULTILINE)
}
if not expected or "InitialPower.matching_product_max" not in expected:
    raise SystemExit("Missing the product maximum theorem")
allowed = {"propext", "Classical.choice", "Quot.sound"}
audit = Path(sys.argv[1]).read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit)
seen = set()
for theorem, raw in reports:
    deps = {word.strip() for word in raw.split(",") if word.strip()}
    if theorem in seen:
        raise SystemExit(f"Duplicate report for {theorem}")
    if deps - allowed:
        raise SystemExit(f"{theorem} depends on {sorted(deps - allowed)}")
    seen.add(theorem)
if seen != expected:
    raise SystemExit(f"Missing {sorted(expected - seen)}. Unexpected {sorted(seen - expected)}")
if re.search(r"\b(error|warning):", audit):
    raise SystemExit("Lean reported diagnostics")
print(f"Verified {len(seen)} public theorems. Only standard Lean axioms appear.")
