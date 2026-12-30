"""Reproduce the sharp readout theorem and the product bounds.

The default run covers the analytic estimates and attainment by
actual complex qubit–qutrit density matrices. With --regions the earlier geometric certificates and the
all-rank implications are also included. In that run the unrestricted
statements retain the original finite hypothesis.
"""
import argparse
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
from cap_replay import require, run, validate_report
import columns_replay as prior

BASIC = [
    ("StripWeights", 8),
    ("StripCapacity", 4),
    ("StripReciprocal", 2),
    ("StripAverage", 6),
    ("StripIntegral", 5),
    ("StripMaximum", 5),
    ("StripAttain", 3),
    ("StripChord", 3),
    ("StripEndpoints", 6),
    ("StripEstimate", 3),
    ("StripThreshold", 4),
    ("StripSharper", 2),
    ("StripExact", 5),
    ("ChordPoint", 6),
    ("ChordLabel", 7),
    ("ChordPair", 5),
    ("ChordMaximum", 4),
]
REGIONS = [
    ("StripGeometry", 6),
    ("StripComplete", 9),
    ("StripRelease", 2),
]


def extend(dest, regions):
    """Copy the requested sources and match every printed declaration."""
    src = dest/"CQC"
    src.mkdir(exist_ok=True)
    rows = (HERE/"readout-axioms.txt").read_bytes().splitlines(keepends=True)
    require(len(rows) == len(set(rows)) == 95, "readout report count")
    order = []
    i = 0
    for name, count in BASIC+(REGIONS if regions else []):
        parent = HERE if (name, count) in REGIONS else ROOT
        f = parent/"CQC"/(name+".lean")
        for dep in re.findall(r"^import CQC\.((?:Strip|Chord)\w+)$", f.read_text(), re.M):
            require(dep in order, "missing or out-of-order dependency "+dep)
        validate_report(f, b"".join(rows[i:i+count]).decode())
        with (src/f.name).open("xb") as out:
            out.write(f.read_bytes())
        order.append(name)
        i += count
    require(i == (95 if regions else 78), "readout declarations")
    return order, b"".join(rows[:i])


def prepare(dest, regions=False, catalogue=None):
    order, expected = [], b""
    if regions:
        order, expected = prior.prepare(dest, True, catalogue)
    extra, records = extend(dest, regions)
    order = order+extra
    expected += records
    require(len(order) == len(set(order)) == (719 if regions else 17),
            "module order")
    require(len(expected.splitlines()) == (6264 if regions else 78),
            "declarations")
    return order, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory")
    parser.add_argument("--regions", action="store_true", help="include the full application")
    parser.add_argument("--catalogue", type=Path, help="reuse comparison sources with --regions")
    parser.add_argument("--generate-only", action="store_true", help="prepare, without compiling")
    args = parser.parse_args()
    if args.catalogue and not args.regions:
        parser.error("--catalogue requires --regions")
    dest = args.directory.resolve()
    catalogue = args.catalogue.resolve() if args.catalogue else None
    dest.mkdir(parents=True, exist_ok=False)
    order, expected = prepare(dest, args.regions, catalogue)
    print("Prepared", len(order), "modules and", len(expected.splitlines()),
          "declaration reports. Compilation is separate.", flush=True)
    if not args.generate_only:
        run(dest, order, None)
        require((dest/"reports.txt").read_bytes() == expected, "dependency report changed")
        print("Lean checked the requested statements. All reports agree.")


if __name__ == "__main__":
    main()
