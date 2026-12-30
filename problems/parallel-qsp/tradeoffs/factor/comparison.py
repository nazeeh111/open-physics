"""Verify or regenerate a short cross-method comparison.

Run with python3 -BSO comparison.py. To regenerate search outputs use
--make NEW_DIR, optionally --resume after an interrupted run.
"""

from argparse import ArgumentParser
from contextlib import redirect_stdout
from csv import writer
from io import StringIO
from json import loads
from pathlib import Path

import factor

HERE = factor.HERE
BASE = factor.BASE
insist = factor.insist


def run(*args, rc=0):
    with redirect_stdout(StringIO()) as stream:
        code = factor.main([*map(str, args), "--json"])
    insist(code == rc, (args, code, rc))
    return loads(stream.getvalue())


def examples(folder, make, resume):
    # Each entry gives a public input, solver, options and expected status.
    for label, problem, method, options, status in [
        ("paired", "beta", "triangle", "--bits 96 --exact --eta 1/100", "optimal"),
        ("apart", "separated", "triangle", "--bits 96 --exact --eta 1/100", "optimal"),
        ("five", "window", "rows", "--exact", "optimal"),
        ("sweep", "window", "cyclic", "", "feasible"),
        ("tiny-48", "near", "triangle", "--exact", "bounded"),
        ("tiny-96", "near", "triangle", "--bits 96 --exact", "optimal"),
        ("mask", "parity", "rows", "--search", "bounded"),
        ("quota", "quota", "triangle", "--exact", "optimal"),
        ("mixed", "slack", "prices", "--exact", "optimal"),
        ("fixed-48", "degrees", "prices", "--exact", "bounded"),
        ("fixed-96", "degrees", "prices", "--bits 96 --exact", "optimal"),
        ("wide", "wide", "rows", "--exact", "optimal"),
        ("pair", "../rates/cases/pair", "triangle", "--exact", "optimal"),
    ]:
        root = HERE if problem.startswith("../") else HERE / "examples"
        src = root / (problem + ".json")
        dst = folder / (label + ".json")
        flags = ["--backend", method, *options.split()]
        rc = 4 if status == "bounded" and "--exact" in flags else 0
        if make:
            x = run("solve", src, dst, *flags, *(["--resume"] if resume else []), rc=rc)
        y = run("verify", src, dst, *flags, rc=rc)
        if make:
            insist((x | {"action": "Rechecked"}) == y, label)
        insist(y["status"] == status and not y["notices"], label)
        yield label, y
    for label, name, method in [
        ("enumerated", "rates/cases/pair", "three"),
        ("cluster", "clusters/cases/endpoint", "clusters"),
        ("strip", "strip/cases/sharp-4-2", "strip"),
    ]:
        source = BASE / (name + ".json")
        proof = BASE / (name + ".proof.json")
        yield label, run("verify", source, proof, "--native", "--backend", method, "--search")
    edge = BASE / "results/edge-2-4"
    for method, key in (("direct", "exact"), ("carrier", "carrier"), ("mesh", "mesh")):
        yield (
            key,
            run(
                "verify",
                edge / "input.json",
                edge / (key + ".json"),
                "--native",
                "--backend",
                method,
                "--search",
            ),
        )


def compare(folder, make, resume):
    result = StringIO()
    table = writer(result, lineterminator="\n")
    table.writerow(
        "case method k q requested_bits allocation K_lower K_upper sufficient_trials copies query_depth_upper eta delta".split()
    )
    for label, row in examples(folder, make, resume):
        b = row["budget"]
        a = row["assumptions"]
        table.writerow(
            (
                label,
                row["backend"],
                row["k"],
                row["q"],
                row.get("bits", ""),
                row["status"],
                *row["chosen"]["K"],
                b["range_runs"],
                b["copies"],
                b["depth_upper"],
                a["eta"],
                a["delta"],
            )
        )
        print(label, row["backend"], row["status"], flush=True)
    dest = folder / "comparison.csv"
    expected = result.getvalue().encode()
    if make and not dest.exists():
        with dest.open("xb") as f:
            f.write(expected)
    insist(dest.read_bytes() == expected, "comparison differs")
    baseline = HERE / "cases/comparison.csv"
    if baseline.exists():
        insist(baseline.read_bytes() == expected, "different release table")
    print("Verified 19 rows including the changed responses and both near ties.")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--make", type=Path, metavar="NEW_DIR")
    mode.add_argument("--check", type=Path, metavar="DIR")
    p.add_argument("--resume", action="store_true")
    args = p.parse_args()
    if args.resume and args.make is None:
        p.error("--resume requires --make")
    if args.make:
        args.make.mkdir(exist_ok=args.resume)
        insist(not args.make.is_symlink(), "expected a case directory")
    compare(args.make or args.check or HERE / "cases", bool(args.make), args.resume)
