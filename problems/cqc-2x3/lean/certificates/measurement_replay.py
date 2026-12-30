"""Replay the qubit measurement proof in Lean. See ../POVM.md.

The input consists of ordinary source files. No CQC finite table is
required. The comparison against the report checks names and
foundations. All mathematical conclusions come from the Lean kernel.
"""

import argparse
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
from cap_replay import require, run, validate_report

PROOFS = [
    ("OrbitScale", 4),
    ("OrbitEndpoint", 5),
    ("OrbitPade", 3),
    ("OrbitFrame", 5),
    ("OrbitPrice", 3),
    ("OrbitDual", 5),
    ("OrbitFisher", 3),
    ("OrbitTurn", 3),
    ("OrbitPath", 6),
    ("OrbitVectors", 6),
    ("OrbitConvex", 5),
    ("OrbitLine", 6),
    ("OrbitBall", 3),
    ("OrbitRates", 9),
    ("OrbitMixture", 3),
    ("OrbitQubit", 8),
    ("OrbitEffects", 4),
    ("OrbitTheorem", 2),
    ("OrbitSpectrum", 6),
    ("OrbitTangent", 6),
    ("OrbitDivergence", 3),
    ("OrbitRelative", 4),
    ("OrbitRare", 4),
    ("OrbitBinary", 9),
    ("OrbitRead", 11),
    ("OrbitMoment", 5),
    ("OrbitSharp", 4),
    ("OrbitOptimal", 3),
    ("OrbitReader", 3),
]
TOTAL = 141


def prepare(directory, root=ROOT):
    """Copy verified proof inputs into a new directory in dependency order."""
    folder = directory / "CQC"
    folder.mkdir(parents=True, exist_ok=False)
    data = (root/"certificates"/"measurement-axioms.txt").read_bytes()
    lines = data.splitlines(keepends=True)
    require(len(lines) == len(set(lines)) == TOTAL, "expected report length")
    offset = 0
    order = []
    for name, count in PROOFS:
        path = root/"CQC"/(name + ".lean")
        for dep in re.findall(r"^import CQC\.(\w+)", path.read_text(), re.M):
            if dep.startswith("Orbit"):
                require(dep in order, "missing earlier import " + dep)
            else:
                require((root/"CQC"/(dep + ".lean")).is_file(), dep)
        validate_report(path, b"".join(lines[offset:offset+count]).decode())
        with (folder / path.name).open("xb") as out:
            out.write(path.read_bytes())
        offset += count
        order.append(name)
    require(len(set(order)) == len(order) == 29 and offset == TOTAL, "manifest")
    audit = root/"certificates"/"MeasurementAudit.lean"
    validate_report(audit, data.decode())
    with (directory / audit.name).open("xb") as out:
        out.write(audit.read_bytes())
    return order, data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="fresh directory for the replay")
    parser.add_argument("--generate-only", action="store_true", help="validate inputs only")
    args = parser.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    order, expected = prepare(dest)
    print("Validated 29 sources and 141 expected reports.", flush=True)
    if args.generate_only:
        return
    run(dest, order, None)
    require((dest/"reports.txt").read_bytes() == expected, "compiled report changed")
    print("All 141 declarations agree with the checked report.")


if __name__ == "__main__":
    main()
