"""Check the disk-support example on a record regenerated from the paper's input.

Run from the pinned Lean project. Supply a new working directory.
The example uses exact integer reductions in Lean. Search is unnecessary.
"""
from pathlib import Path
import argparse
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import cap_replay
import record_replay
import disk_sample

require = cap_replay.require


def generate(dest):
    order = record_replay.generate(dest)
    require("RecordB01" in order, "missing record B01")
    src = dest/"CQC"
    run = ["RecordB01"]

    def append(n):
        require(n not in run, n)
        shutil.copyfile(HERE/"CQC"/(n+".lean"), src/(n+".lean"))
        run.append(n)

    disk_sample.verify(src/"RecordB01.lean")
    append("DiskSample")
    append("DiskBand")
    return run


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("--generate-only", action="store_true")
    args = p.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(exist_ok=False, parents=True)
    modules = generate(dest)
    print(f"Prepared {len(modules)} modules through {modules[-1]}.", flush=True)
    if args.generate_only:
        return
    cap_replay.run(dest, modules, None)
    expected = HERE/"disk-band-axioms.txt"
    require((dest/"reports.txt").read_bytes() == expected.read_bytes(), "dependency report mismatch")


if __name__ == "__main__":
    main()
