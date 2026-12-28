"""Rebuild the single test for the archived matrix and disk data.

Compiling the implications does not certify the returned Boolean.
Use --records or --all to perform additional numerical evaluations.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import direction_archive
import matrix_archive
import matrix_table
import rectangle_replay
import run_matrices
import visit_index
from record_replay import check_hashes, require


def append_tables(dest, modules):
    src = dest/"CQC"
    matrix_archive.prepare(src, dest/"plans", matrix_archive.load())
    direction_archive.prepare(src)
    modules.extend(["MatrixTable", "DirectionTable"])
    for name in ("MatrixExecution", "RowChecks", "ArchiveTable"):
        file = name+".lean"
        require(not (src/file).exists(), "duplicate "+file)
        shutil.copyfile(HERE/"CQC"/file, src/file)
        modules.append(name)
    require(len(set(modules)) == len(modules), "repeated module")


def generate(dest):
    modules = rectangle_replay.generate(dest, "frame")
    src = dest/"CQC"
    visits = visit_index.generate(src, src)
    require(check_hashes(src, "visits", [n+".lean" for n in visits]) == visits,
            "visit order")
    modules.extend(visits)
    append_tables(dest, modules)
    require(len(modules) == 110, "joint module count")
    return modules


def reports():
    names = ["matrix-table", "direction-table", "matrix-execution", "row-checks", "archive-table"]
    return b"".join((HERE/(n+"-axioms.txt")).read_bytes() for n in names)


def evaluate(dest, rows, indices, lib=None):
    env = dict(os.environ)
    root = lib if lib is not None else dest/"lib"
    env["LEAN_PATH"] = str(root.resolve())+os.pathsep+env.get("LEAN_PATH", "")
    cmd = ["lean", "-j1", "-s131072", "-DwarningAsError=true", "--run",
           str(HERE/"RunTable.lean"), *map(str, indices)]
    leaves = directions = 0
    with (dest/"execution.txt").open("x") as out:
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True, env=env) as child:
            try:
                for number, i in enumerate(indices, 1):
                    name, entry = rows[i]
                    count = 1 if name[1] == "T" else 2
                    expected = [str(i), *map(str, entry["box"]), str(entry["leaves"]),
                                str(count), "passed"]
                    line = child.stdout.readline()
                    require(line.split() == expected, f"{name}: expected {expected}, got {line!r}")
                    out.write(name+" "+line)
                    out.flush()
                    leaves += entry["leaves"]
                    directions += count
                    if len(indices) <= 16 or number % 16 == 0:
                        print(number, name, leaves, "matrix leaves,", directions, "directions", flush=True)
                require(child.stdout.read() == "" and child.wait() == 0, "incomplete execution")
            except BaseException:
                if child.poll() is None:
                    child.terminate()
                raise
    if len(indices) == 1753:
        require((leaves, directions) == (5608, 3226), "wrong totals")
    print("Executed", len(indices), "records with", 18*leaves, "control matrices and",
          directions, "disk directions.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--generate-only", action="store_true")
    mode.add_argument("--records", nargs="+", help="also evaluate the listed records")
    mode.add_argument("--all", action="store_true", help="also evaluate all 1,753 records")
    args = parser.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    modules = generate(dest)
    rows = matrix_table.load(dest/"plans", dest/"CQC")
    indices = run_matrices.selection(rows, args.records, args.all)
    print("Prepared", len(modules), "modules.", flush=True)
    if args.generate_only:
        return
    cap_replay.run(dest, modules, None)
    expected = ((HERE/"rectangle-frame-axioms.txt").read_bytes() +
                (HERE/"matrix-index-axioms.txt").read_bytes() + reports())
    require((dest/"reports.txt").read_bytes() == expected, "joint dependency reports")
    if args.all or args.records:
        evaluate(dest, rows, indices)


if __name__ == "__main__":
    main()
