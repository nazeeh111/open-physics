"""Check the geometric and physical implications for a fixed 327-address list.

Run under lake env with a trusted library of the earlier declarations.
The five modules do not import a Boolean test result. Their row premise
is exactly the type proved in the separately built RestoredRows.checked.
"""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import proof_queue as q
from cap_replay import ROOT, DATA, require, validate_report
import reach_geometry as geometry

ORDER = ["ReachGeometry", "ReachLocation", "LightPurity", "ReachPhysical", "ReachEstimate"]
COUNTS = [6, 1, 2, 7, 3]


def prepare(dest):
    geometry.verify(DATA)
    raw = (HERE/"reach-axioms.txt").read_bytes()
    lines = raw.splitlines(keepends=True)
    require(len(lines) == len(set(lines)) == sum(COUNTS), "report count")
    (dest/"CQC").mkdir(parents=True, exist_ok=True)
    offset = 0
    for name, count in zip(ORDER, COUNTS, strict=True):
        src = HERE/"CQC"/(name+".lean")
        require(len(re.findall(r"^#print axioms (\S+)$", src.read_text(), re.M)) == count,
                "unexpected number of reports for "+name)
        validate_report(src, b"".join(lines[offset:offset+count]).decode())
        q.keep(dest/"CQC"/src.name, src.read_bytes())
        offset += count
    q.keep(dest/"expected.txt", raw)
    q.keep(dest/"sources.json", q.encode(q.sources(dest/"CQC", ORDER)))
    return raw


def replay(dest):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = str(dest/"lib")+os.pathsep+env.get("LEAN_PATH", "")
    args = ["lean", "-s131072", "-j1", "-DwarningAsError=true", "--run",
            str(HERE/"RecheckModules.lean"), *("CQC."+n for n in ORDER)]
    text = subprocess.check_output(args, cwd=ROOT, env=env)
    require(re.search(rb"Passed 5 modules with [1-9][0-9]* replayed, \d+ repeated and "
                      rb"0 excluded declarations\.\s*\Z", text), "incomplete replay")
    q.keep(dest/"strict.txt", text)
    print(text.decode().strip())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="new output folder")
    p.add_argument("--library", type=Path, help="lib/CQC from a trusted prerequisite build")
    p.add_argument("--jobs", type=int, default=1, help="simultaneous Lean processes")
    p.add_argument("--resume", action="store_true", help="continue a trusted earlier build")
    p.add_argument("--generate-only", action="store_true", help="verify inputs and stop before Lean")
    p.add_argument("--recheck", action="store_true", help="replay all five modules after compiling")
    args = p.parse_args()
    if args.generate_only and args.recheck:
        p.error("a kernel replay needs compilation")
    if args.jobs < 1 or (not args.generate_only and args.library is None):
        p.error("use a positive job count and supply --library for compilation")
    dest = args.directory.resolve()
    if not args.resume:
        dest.mkdir(parents=True, exist_ok=False)
    require(dest.is_dir(), "missing output directory")
    expected = prepare(dest)
    if args.generate_only:
        print("Five sources verified. No Lean compilation requested.")
        return
    lib = args.library.resolve(strict=True)
    require(not dest.is_relative_to(lib) and not lib.is_relative_to(dest), "overlapping paths")
    actual = q.build(dest, ORDER, expected, args.jobs, original=lib)
    require(actual == expected, "different dependency reports")
    print("Lean verified five modules and all 19 reports. The arithmetic is a separate build.")
    if args.recheck:
        replay(dest)


if __name__ == "__main__":
    main()
