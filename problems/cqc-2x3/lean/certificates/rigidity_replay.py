"""Recheck the near-equality lemmas with the pinned Lean installation.

The default run uses the ordinary project dependencies. With --regions
the seven verified rows are regenerated first, including the physical
conclusions. Only the additional formal proofs use the new report file.
"""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
from cap_replay import require, run, validate_report
import seven_replay

BASIC = [
    ("RigidMoment", 4), ("RigidEnergy", 7), ("RigidReadout", 4),
    ("RigidBudget", 6), ("RigidCycle", 6), ("RigidDistance", 3),
    ("RigidSharp", 5), ("RigidRounding", 6), ("RigidProduct", 6),
]
REGIONS = [("RigidRegions", 6), ("RigidWeights", 8), ("RigidCenter", 5)]


def extend(dest, regions):
    """Validate sources and copy to a new compilation directory."""
    src = dest/"CQC"
    src.mkdir(exist_ok=True)
    lines = (HERE/"rigidity-axioms.txt").read_bytes().splitlines(keepends=True)
    require(len(lines) == len(set(lines)) == 66, "near-equality report size")
    at = 0
    order = []
    for name, count in BASIC+(REGIONS if regions else []):
        parent = HERE if (name, count) in REGIONS else ROOT
        f = parent/"CQC"/(name+".lean")
        validate_report(f, b"".join(lines[at:at+count]).decode())
        with (src/f.name).open("xb") as out:
            out.write(f.read_bytes())
        at += count
        order.append(name)
    require(at == (66 if regions else 47), "new reports")
    return order, b"".join(lines[:at])


def prepare(dest, regions=False, catalogue=None):
    order, expected = [], b""
    if regions:
        order, expected = seven_replay.prepare(dest, True, catalogue)
    extra, reports = extend(dest, regions)
    order = order+extra
    expected += reports
    require(len(order) == len(set(order)) == (678 if regions else 9), "module order")
    require(len(expected.splitlines()) == (6060 if regions else 47), "report count")
    return order, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory")
    parser.add_argument("--regions", action="store_true", help="include the regional proofs")
    parser.add_argument("--catalogue", type=Path, help="reuse the catalogue with --regions")
    parser.add_argument("--generate-only", action="store_true", help="prepare inputs only")
    args = parser.parse_args()
    dest = args.directory.resolve()
    catalogue = args.catalogue.resolve() if args.catalogue else None
    if catalogue is not None and not args.regions:
        parser.error("--catalogue requires --regions")
    dest.mkdir(parents=True, exist_ok=False)
    order, expected = prepare(dest, args.regions, catalogue)
    print("Prepared", len(order), "modules and", len(expected.splitlines()),
          "expected reports. Compilation is separate.", flush=True)
    if not args.generate_only:
        run(dest, order, None)
        require((dest/"reports.txt").read_bytes() == expected, "Lean report changed")
        print("All requested dependency reports agree.")


if __name__ == "__main__":
    main()
