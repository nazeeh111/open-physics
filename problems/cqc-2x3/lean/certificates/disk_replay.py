"""Check the disk-support examples on records regenerated from the paper's input.

Run from the pinned Lean project. Supply a new working directory.
The examples use exact integer reductions in Lean. Search is unnecessary.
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
import disk_cells
import disk_unrestricted

require = cap_replay.require


def generate(dest,through):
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
    if through == "band":
        return run
    append("DiskAround")
    if through == "contact":
        return run
    disk_cells.controls()
    require("RecordU01" in order, "missing record U01")
    run.append("RecordU01")
    disk_unrestricted.audit(src/"RecordU01.lean",HERE.parent)
    append("DiskURows")

    def direction(record,arm,rev):
        name = "Disk"+arm[0].upper()+arm[1:]
        raw = (HERE/"disks"/(record+"-"+str(int(rev))+".tree")).read_text()
        cell = disk_cells.load(raw)
        require("\n".join(cell.lines())+"\n" == raw, "noncanonical tree "+name)
        term = disk_cells.module(cell, arm, record, rev)
        require(term.encode() == (HERE/"CQC"/(name+".lean")).read_bytes(), "term "+name)
        (src/(name+".lean")).write_text(term)
        run.append(name)

    direction("U01_0001","uFront",False)
    direction("U01_0001","uBack",True)
    append("DiskUProved")
    return run


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("--through", choices=["band","contact","u01"], default="u01")
    p.add_argument("--generate-only", action="store_true")
    args = p.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(exist_ok=False, parents=True)
    modules = generate(dest,args.through)
    print(f"Prepared {len(modules)} modules through {modules[-1]}.", flush=True)
    if args.generate_only:
        return
    cap_replay.run(dest, modules, None)
    expected = HERE/("disk-"+args.through+"-axioms.txt")
    require((dest/"reports.txt").read_bytes() == expected.read_bytes(), "dependency report mismatch")


if __name__ == "__main__":
    main()
