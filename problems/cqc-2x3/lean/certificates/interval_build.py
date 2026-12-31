"""Build a small disjoint part of the open table from the original project.

Use a new directory for each run. Preparation copies Lean sources and regenerates
the original numeric input, then asks Lake for the dependency graph of
RowIntervals only. No result of an external calculation is used as a proof.
"""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import cap_replay
import interval_replay as iv
import matrix_table
import remaining_rows
import run_table
from record_replay import require


def put(f, data):
    with f.open("xb") as out:
        out.write(data)


def direct(rows, lo, hi):
    """An interval of fresh decisions. Neither a reused row nor a hole is allowed."""
    iv.bounds(lo, hi)
    require(len(rows) == iv.WIDTH, "wrong table size")
    require(remaining_rows.DONE.isdisjoint(range(lo, hi)), "already in the joint proof")
    require(len({n for n, _ in rows}) == iv.WIDTH, "duplicate input")
    for i in range(lo, hi):
        label = rows[i][0]
        for side in ("Matrix", "Disk"):
            yield iv.named(i, side), iv.decision(i, label, side)
    yield join(lo, hi)


def join(lo, hi):
    """Require a kernel proof for both tests at every intermediate address."""
    names = [iv.named(i, k) for i in range(lo, hi) for k in ("Matrix", "Disk")]
    imports = "".join("import CQC."+n+"\n" for n in names)
    terms = [f"Segment.pair ({i} : Address) Checked.matrix{i} Checked.disk{i}"
             for i in range(lo, hi)]
    body = remaining_rows.seg.balanced(["("+t+")" for t in terms], "Segment.join")
    name = f"ClosedRows{lo}To{hi}"
    return name, imports+f"""
namespace CQC.Cover.Boxes.Recorded.Concrete
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem rows{lo}to{hi} : Segment {lo} {hi} :=
  {body}

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.rows{lo}to{hi}
"""


def prepare(dest, lo, hi):
    iv.bounds(lo, hi)
    require(remaining_rows.DONE.isdisjoint(range(lo, hi)), "already in the joint proof")
    dest.mkdir(parents=True, exist_ok=False)
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        shutil.copyfile(ROOT/name, dest/name)
    run_table.generate(dest)
    src = dest/"CQC"
    rows = matrix_table.load(dest/"plans", src)
    for f in (ROOT/"CQC").glob("*.lean"):
        target = src/f.name
        if target.exists():
            require(f.name == "TileIndex.lean" and f.read_bytes() == target.read_bytes(),
                    "conflicting input "+f.name)
        else:
            put(target, f.read_bytes())
    put(src/"RowIntervals.lean", (HERE/"CQC/RowIntervals.lean").read_bytes())
    tests = list(direct(rows, lo, hi))
    for name, text in tests:
        put(src/(name+".lean"), text.encode())
    modules = set()
    maths = set()

    def visit(n):
        if n in modules:
            return
        modules.add(n)
        for dep in re.findall(r"^import (\S+)", (src/(n+".lean")).read_text(), re.M):
            if dep.startswith("CQC."):
                visit(dep[4:])
            elif dep.startswith("Mathlib."):
                maths.add(dep)
            else:
                require(dep in ("Std", "Init"), dep)

    visit("RowIntervals")
    require(len(modules) == 600 and len(maths) == 47, "changed dependency graph")
    put(dest/"cache-input.txt", ("\n".join(sorted(maths))+"\n").encode())
    print(f"Prepared {hi-lo} fresh rows. The library requires {len(modules)} CQC modules.")
    print("No decision has been checked yet.")


def verify(dest, lo, hi):
    src = dest/"CQC"
    rows = matrix_table.load(dest/"plans", src)
    tasks = list(direct(rows, lo, hi))
    require((dest/"lake-manifest.json").read_bytes() == (ROOT/"lake-manifest.json").read_bytes(),
            "Lake changed the pinned manifest")
    version = subprocess.check_output(["lean", "--version"], cwd=dest, text=True)
    require("version 4.19.0," in version, "unexpected compiler")
    print(version.strip(), flush=True)
    lib = dest/".lake/build/lib/lean/CQC"
    require((lib/"RowIntervals.olean").is_file(), "build RowIntervals first")
    for n, t in tasks:
        require((src/(n+".lean")).read_bytes() == t.encode(), "changed decision "+n)
        require(not (lib/(n+".olean")).exists(), "existing output "+n)
    for n, t in tasks:
        f, obj = src/(n+".lean"), lib/(n+".olean")
        print("Compiling", n, hashlib.sha256(t.encode()).hexdigest(), flush=True)
        start = time.monotonic()
        cmd = ["lean", "-j1", "-s131072", "-DwarningAsError=true", "--root=.", "-o", str(obj), str(f)]
        proc = subprocess.run(cmd, cwd=dest, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = proc.stdout.decode()
        print(output, flush=True)
        require(proc.returncode == 0 and obj.is_file() and obj.stat().st_size, n)
        cap_replay.validate_report(f, output)
        require(f.read_bytes() == t.encode() and len(output.splitlines()) == 1, n)
        print("Accepted", n, round(time.monotonic()-start, 2), "seconds", flush=True)
    require(len(tasks) == 2*(hi-lo)+1, "incomplete selection")
    print(f"Lean checked both tests throughout [{lo},{hi}) and their join.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("prepare", "verify"))
    p.add_argument("dest", type=Path)
    p.add_argument("lo", type=int)
    p.add_argument("hi", type=int)
    args = p.parse_args()
    (prepare if args.action == "prepare" else verify)(args.dest.resolve(), args.lo, args.hi)


if __name__ == "__main__":
    main()
