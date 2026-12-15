"""Show Lean diagnostics in GitHub Actions and verify the downstream axiom lists."""
import argparse
from collections import defaultdict
from pathlib import Path
import re

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
LOCATION = re.compile(
    r"(?:^|/|\s)(Battery/[A-Za-z0-9_]+\.lean|Acceptance\.lean|Battery\.lean):(\d+):(\d+):"
)
AXIOMS = re.compile(r"'(Battery\.[A-Za-z0-9_.]+)' depends on axioms: \[([^\]]*)\]")


def show(kind, name, line, lines):
    # Keep each annotation within the displayed size limit.
    chunks = []
    for entry in lines:
        if chunks and len("\n".join(chunks + [entry]).encode()) > 3650:
            emit(kind, name, line, "\n".join(chunks))
            chunks.clear()
        chunks.append(entry)
    if chunks:
        emit(kind, name, line, "\n".join(chunks))


def emit(kind, name, line, message):
    data = message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    print(f"::{kind} file=problems/battery-locality/lean/{name},line={line}::{data}")


def audit(lines, source):
    expected = re.findall(r"^#print axioms (Battery\.[A-Za-z0-9_.]+)$", source, re.M)
    if "Battery.Qubit.order" not in expected or "Battery.Qubit.pointwise" not in expected:
        raise SystemExit("Missing the main theorem audit in Acceptance.lean")
    actual = []
    for line in lines:
        match = AXIOMS.fullmatch(line)
        if not match:
            continue
        actual.append(match[1])
        extra = set(match[2].split(", ")) - STANDARD
        if extra:
            raise SystemExit(f"Unexpected axioms for {match[1]}: {sorted(extra)}")
    if expected != actual:
        raise SystemExit(f"Incomplete or out-of-order axiom report. Expected {expected}, saw {actual}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    lines = re.sub(r"\x1b\[[0-9;]*m", "", args.log.read_text(errors="replace")).splitlines()
    groups = defaultdict(list)
    where = {}
    seen = None
    for line in lines:
        match = LOCATION.search(line)
        if match:
            seen = match[1]
            where.setdefault(seen, match[2])
        elif re.match(r"^(?:✖|✔|⚠|ℹ|trace:|Some required builds|error: Lean|error: build|info:)", line):
            seen = None
        if seen:
            groups[seen].append(line)
    for name, entries in groups.items():
        kind = "error" if any("error:" in ln for ln in entries) else "warning"
        show(kind, name, where[name], entries)
    if args.audit:
        show("notice", "Acceptance.lean", 1, [s for s in lines if AXIOMS.fullmatch(s)])
        audit(lines, Path(__file__).with_name("Acceptance.lean").read_text())


if __name__ == "__main__":
    main()
