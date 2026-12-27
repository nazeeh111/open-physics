"""Evaluate the integer matrix predicate on the archived Lean entries.

An execution is a numerical check. It does not declare a theorem in Lean.
Theorem MatrixExecution.sound is checked separately during compilation.
Default selection: one short calculation in each family.
"""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import matrix_archive as tables
import matrix_table
import record_replay
import visit_index
from record_replay import require

SAMPLES = ["B01_0001", "T01_0002", "U01_0001"]


def stage(dest):
    modules = record_replay.generate(dest)
    src = dest/"CQC"
    extra = visit_index.generate(src, src)
    require(record_replay.check_hashes(src, "visits", [n+".lean" for n in extra]) == extra,
            "visit source digest")
    modules.extend(extra)
    tables.prepare(src, dest/"plans", tables.load())
    modules.append("MatrixTable")
    shutil.copyfile(HERE/"CQC"/"MatrixExecution.lean", src/"MatrixExecution.lean")
    modules.append("MatrixExecution")
    require(len(modules) == len(set(modules)) == 31, "module list")
    return modules


def selection(rows, names, everything):
    keys = {label[1:]: i for i, (label, _) in enumerate(rows)}
    require(len(keys) == len(rows) == 1753, "index size")
    if everything:
        return list(range(len(rows)))
    chosen = names if names is not None else SAMPLES
    require(chosen and len(set(chosen)) == len(chosen), "missing or duplicate selection")
    require(all(tag in keys for tag in chosen), "unknown record")
    return [keys[tag] for tag in chosen]


def evaluate(dest, rows, indices, path=None):
    env = dict(os.environ)
    lib = path if path is not None else dest/"lib"
    env["LEAN_PATH"] = str(lib.resolve())+os.pathsep+env.get("LEAN_PATH", "")
    cmd = ["lean", "-j1", "-s131072", "-DwarningAsError=true", "--run",
           str(HERE/"RunMatrices.lean"), *map(str, indices)]
    count = leaves = 0
    with (dest/"evaluation.txt").open("x") as report:
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True, env=env) as child:
            try:
                for i in indices:
                    label, entry = rows[i]
                    tokens = [str(i), *map(str, entry["box"]), str(entry["leaves"]), "passed"]
                    line = child.stdout.readline()
                    require(line.split() == tokens, f"{label}: expected {tokens}, got {line!r}")
                    count += 1
                    leaves += entry["leaves"]
                    report.write(label+" "+line)
                    report.flush()
                    if count % 16 == 0 or len(indices) <= 16:
                        print(count, label, leaves, "leaves", flush=True)
                require(child.stdout.read() == "" and child.wait() == 0, "incomplete execution")
            except BaseException:
                if child.poll() is None:
                    child.terminate()
                raise
    require(count == len(indices), "record count")
    if len(indices) == 1753:
        require(leaves == 5608, "leaf count")
    print(f"Executed {count} records on {leaves} leaves. "
          f"Evaluated {18*leaves} interval control matrices.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--records", nargs="+", help="one or more labels such as B01_0001")
    choice.add_argument("--all", action="store_true", help="all entries, long calculation")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    modules = stage(dest)
    rows = matrix_table.load(dest/"plans", dest/"CQC")
    indices = selection(rows, args.records, args.all)
    print(f"Prepared {len(modules)} modules, selected {len(indices)} records.", flush=True)
    if args.generate_only:
        return
    cap_replay.run(dest, modules, None)
    expected = b"".join((HERE/(key+"-axioms.txt")).read_bytes()
                        for key in ("matrix-index", "matrix-table", "matrix-execution"))
    require((dest/"reports.txt").read_bytes() == expected, "theorem dependency reports")
    evaluate(dest, rows, indices)


if __name__ == "__main__":
    main()
