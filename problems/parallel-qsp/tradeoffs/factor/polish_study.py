"""Generate or replay the deterministic polish comparisons.

Use --make NEW_DIRECTORY to write a fresh experiment. Interrupted generation
can resume with --resume. One process, one writer per directory. Elapsed and
process CPU times are observational, outside of the mathematical evidence.
"""

import csv
from argparse import ArgumentParser
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from time import perf_counter_ns, process_time_ns

import factor  # Registers the sibling solvers before their imports.

# isort: split
from polish_cases import cases, gaussian, panel

HERE = Path(__file__).resolve().parent
BITS = 48


def require(ok, message):
    if not ok:
        raise ValueError(message)


def cli(*argv, status=0):
    text = StringIO()
    wall, cpu = perf_counter_ns(), process_time_ns()
    with redirect_stdout(text):
        code = factor.main([*map(str, argv), "--json"])
    cpu = process_time_ns() - cpu
    wall = perf_counter_ns() - wall
    require(code == status, (argv, code))
    # The public JSON report uses strings for all non-integral quantities.
    return factor.decode(text.getvalue().encode()), cpu, wall


def put(path, data, create):
    if not path.exists() and create:
        with path.open("xb") as f:
            f.write(data)
    require(path.read_bytes() == data, f"different data at {path}")


def table(rows):
    buf = StringIO()
    writer = csv.DictWriter(buf, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return buf.getvalue().encode()


def run(root, make, resume=False, fixtures=cases):
    if make:
        root.mkdir(exist_ok=resume)
    results = []
    timings = []
    for name, data in fixtures():
        inp = root / (name + ".json")
        proof = root / (name + ".proof.json")
        put(inp, (factor.encode(data) + "\n").encode(), make)
        expected = cli("inspect", inp)[0]["backend"]
        extra = []
        if name == "purity":
            tau, bias = gaussian(data)
            extra = ["--tail", str(bias)]
            print("purity tau", tau, "bias at most", bias, flush=True)
        timing = root / (name + ".time.json")
        if make and not proof.exists():
            result, cpu, wall = cli(
                "solve", inp, proof, "--backend", "polish", "--bits", BITS, *extra
            )
            raw = {"case": name, "solve_cpu_ns": cpu, "solve_wall_ns": wall}
            put(timing, (factor.encode(raw) + "\n").encode(), True)
        else:
            result = None
        rechecked, cpu, wall = cli(
            "verify", inp, proof, "--backend", "polish", "--bits", BITS, *extra
        )
        require(
            rechecked["stage"] == rechecked["stages"] or rechecked["exact_choice"],
            "unfinished experiment",
        )
        if result is not None:
            require(result | {"action": "Rechecked"} == rechecked, "solve/verify disagreement")
        if make:
            # A lost timing after publication of a valid proof remains missing.
            raw = (
                factor.decode(timing.read_bytes())
                if timing.exists()
                else {"case": name, "solve_cpu_ns": "", "solve_wall_ns": ""}
            )
            timings.append(dict(raw, verify_cpu_ns=cpu, verify_wall_ns=wall))
        base = rechecked["comparison"]
        row = {
            "case": name,
            "auto": expected,
            "sites": rechecked["site_count"],
            "degree": rechecked["amplitude_degree"],
            "k": data["k"],
            "q": data["q"],
            "status": rechecked["status"],
            "comparison": base["result"],
            "cyclic_lo": base["chosen"]["K"][0],
            "cyclic_hi": base["chosen"]["K"][1],
            "K_lo": rechecked["chosen"]["K"][0],
            "K_hi": rechecked["chosen"]["K"][1],
            "cyclic_trials": base["range_runs"],
            "trials": rechecked["budget"]["range_runs"],
            "checked_cells": rechecked["subdivision"]["cells"],
            "certificate_bytes": proof.stat().st_size,
        }
        results.append(row)
        print(
            name,
            "auto",
            expected,
            "cyclic",
            row["cyclic_lo"],
            "polish",
            row["K_hi"],
            "cells",
            row["checked_cells"],
            "verify_cpu_s",
            round(cpu / 1e9, 5),
            flush=True,
        )
    put(root / "results.csv", table(results), make)
    if make and not (root / "timings.csv").exists():
        put(root / "timings.csv", table(timings), True)
    print("All recorded cost bounds and rows agree.")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--make", type=Path)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--root", type=Path, default=HERE / "polish")
    ap.add_argument("--panel", action="store_true", help="use twelve unfiltered seeded cases")
    opt = ap.parse_args()
    require(not opt.resume or opt.make, "--resume requires --make")
    require(
        not opt.panel or opt.make or opt.root != HERE / "polish",
        "use --make or --root for panel",
    )
    run(opt.make or opt.root, opt.make is not None, opt.resume, panel if opt.panel else cases)
