"""Run the public replay suites in separate processes.

The default runs the standard suite. The optional larger replays for
cells, Gaussian gates and Gaussian cap comparisons run separately. --quick
is a smaller subset. --numerical runs only floating-point regressions.
Use --only NAME for a targeted repeat. No cached success is trusted.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import os
from pathlib import Path
from subprocess import run, PIPE, STDOUT
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
QUICK = {
    "objects": "two_sites.py",
    "principles": "principles.py",
    "negative": "negative.py",
    "prices": "cover_tests.py",
    "plans": "plan_tests.py",
    "relative": "relative_tests.py",
    "compressed": "../relative/replay.py",
    "rates": "rate_check.py",
    "phase": "phase_check.py",
    "ensemble": "ensemble.py",
    "cell": "cell_check.py",
    "fields": "field_check.py",
    "szego": "szego.py",
    "curvature": "spare_arc.py",
    "filter_budget": "gauss_budget.py",
    "threshold": "kernel_game.py",
    "game_controls": "game_tests.py",
    "tables": "paper_tables.py",
}
STUDIES = {
    "angles": "angle_tests.py",
    "cells": "cells_study.py",
    "cycles": "cycle_study.py",
    "counts": "count_study.py",
    "paired": "paired_tests.py",
    "gaussian": "gaussian_study.py",
    "peak": "peak_study.py",
    "precision": "precision_study.py",
    "flat": "flat_study.py",
    "width": "width_study.py",
    "compact": "compact_tests.py",
    "marked": "marked.py",
    "angle_study": "angle_study.py",
    "grid": "report.py",
    "pairing": "matching_study.py",
    "cover": "cover_study.py",
    "ties": "optimal_count.py",
    "relative_grid": "relative_study.py",
    "extra": "additional.py",
    "pointer": "pointer_check.py ../pointer/input.json ../pointer/proof.json",
    "planning": "menus.py",
    "rounds": "rounds.py",
    "signs": "sign_only.py",
}
NUMERICAL = {
    "angle_history": "angle_tests.py --history",
    "baselines": "baselines.py",
    "compact_history": "compact_tests.py --history",
    "count_history": "count_study.py --history",
    "dense": "circuit_test.py",
    "regressions": "regress.py --large",
    "history": "additional.py --history",
    "adjust": "relative_tests.py --generate",
    "simulation": "rounds.py --simulate --fit",
    "simulate_menu": "menus.py --simulate",
}


def inventory():
    out = {}
    for name in ("angular", "cells", "counts", "cycles", "results", "extra", "planning", "statistics", "matching", "pointer",
                 "covers", "relative"):
        for path in (HERE.parent/name).rglob("*"):
            if path.is_file() and path.suffix in {".csv",".json"}:
                out[path] = sha256(path.read_bytes()).digest()
    return out


def invoke(name, command, numerical, verbose):
    flags = "-BOu" if numerical else "-BSOu"
    args = [sys.executable, flags, *command.split()]
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1",
               OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("PYTHONPATH", None)
    t = monotonic()
    print(f"+ {name} {command}", flush=True)
    result = run(args, cwd=HERE, env=env, stdout=PIPE, stderr=STDOUT, text=True)
    lines = result.stdout.rstrip().splitlines()
    if result.returncode:
        print(name, result.stdout, flush=True)
        raise ValueError(f"{name} exited with {result.returncode}")
    if verbose:
        print(result.stdout, flush=True)
    details = lines[-1][:240] if lines else ""
    print(f"OK {name} ({monotonic()-t:.1f}s) {details}", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--quick", action="store_true")
    group.add_argument("--numerical", action="store_true")
    parser.add_argument("--only", action="append", help="restrict the selected suite to this name")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    tests = NUMERICAL if args.numerical else QUICK if args.quick else {**QUICK, **STUDIES}
    if args.jobs < 1 or set(args.only or [])-tests.keys():
        parser.error("use positive jobs and select test names from --list for this suite")
    names = list(dict.fromkeys(args.only or tests))
    if args.list:
        for name in names:
            print(name, tests[name])
        return
    t = monotonic()
    original = inventory()
    print("Python", sys.version.split()[0], "files", len(original), flush=True)
    if args.numerical:
        from importlib.metadata import version
        print("NumPy", version("numpy"), flush=True)
    errors = []
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        done = [workers.submit(invoke, name, tests[name], args.numerical, args.verbose)
                for name in names]
        for future in as_completed(done):
            try:
                future.result()
            except Exception as error:
                errors.append(str(error))
    if original != inventory():
        errors.append("evidence changed during replay")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"{len(names)} checks passed in {monotonic()-t:.1f}s. Evidence unchanged.")


if __name__ == "__main__":
    main()
