"""Proof replay for the three-column estimate.

The ordinary run includes the all-rank theorem at two fair readouts.
With --regions it also proves the product estimate on the closed
square and reduces the full problem to the original finite test.
"""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
from cap_replay import require, run, validate_report
import rigidity_replay as prior

BASIC = [
    ("RigidPair", 4),
    ("RigidRows", 6),
    ("RigidControl", 5),
    ("RigidVariance", 5),
    ("RigidMatrix", 7),
    ("RigidNorm", 9),
    ("RigidAssociator", 4),
    ("RigidTesting", 5),
    ("RigidScales", 6),
    ("RigidSelected", 3),
    ("RigidWeighted", 4),
    ("RigidJordan", 2),
    ("RigidSpread", 5),
    ("RigidFrames", 9),
    ("RigidShape", 5),
    ("RigidTransport", 5),
    ("RigidModulus", 8),
    ("RigidBits", 4),
    ("RigidLaw", 4),
    ("RigidResult", 4),
]
REGIONS = [("RigidClose", 5)]


def extend(dest, regions):
    """Match declaration names and dependencies, then copy each proof source."""
    src = dest/"CQC"
    src.mkdir(exist_ok=True)
    lines = (HERE/"columns-axioms.txt").read_bytes().splitlines(keepends=True)
    require(len(lines) == len(set(lines)) == 109, "report size")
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
    require(at == (109 if regions else 104), "three-column reports")
    return order, b"".join(lines[:at])


def prepare(dest, regions=False, catalogue=None):
    order, expected = prior.prepare(dest, regions, catalogue)
    extra, reports = extend(dest, regions)
    order = order+extra
    expected += reports
    require(len(order) == len(set(order)) == (699 if regions else 29), "module order")
    require(len(expected.splitlines()) == (6169 if regions else 151), "declarations")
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
