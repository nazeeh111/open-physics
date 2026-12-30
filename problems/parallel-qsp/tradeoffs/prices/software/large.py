"""Rebuild or replay large and prescribed-degree allocation certificates.

With no arguments, verify every supplied proof against independently
regenerated rational inputs and compare the derived summary. To repeat
generation, supply --make NEW_DIRECTORY. Existing checkpoints there
are touched only with --resume. Step limits count node steps per case.
"""

from argparse import ArgumentParser
from csv import DictWriter
from io import StringIO
from pathlib import Path

from examples import inputs
from price_check import decimal, decode, need, read, verify
from price_solve import Journal, Search
from resources import resources
from study_files import write_once

BITS = 48
CASES = Path(__file__).resolve().parent.parent / "cases"


def instances():
    for power, index, complex_pair in (
        (12, 1, False),
        (12, 4, True),
        (48, 3, False),
        (128, 1, False),
        (128, 4, True),
    ):
        data = inputs(power, complex_pair, index)
        n = 10**power
        q = data["q"]
        name = ("mixed" if complex_pair else "real") + f"-{power}"
        yield name + "-free", data
        if power != 48:
            yield name + "-half", data | {"degrees": [n // 2, n // 2]}
            yield name + "-fill", data | {"degrees": [n - q, q]}
    yield "three", {"k": 3, "q": 1, "sites": [[-1, 1], [0, 1], [1, 1]]}
    yield "window", {"k": 4, "q": 16, "sites": [[0, 60], [-1, 2], [1, 2]]}
    yield (
        "offset",
        {"k": 3, "q": 2, "degrees": [0, 1, 2], "sites": [["-1e-25", 1], ["1e-25", 2]]},
    )


def produce(path, problem, steps, resume, bits):
    file = Journal(path, problem, resume)
    previous = None if file.previous is None else decode(file.previous)
    need(file.previous is None or previous is not None, "null checkpoint")
    search = Search(problem, bits, previous)
    if previous is None or (not search.finished and steps):
        search.run(steps, file.save, every=20)
    file.unchanged()


def study(args):
    folder = args.make or args.cases
    if args.make:
        folder.mkdir(exist_ok=True)
        need(not folder.is_symlink(), "use a regular directory")
    complete = True
    rows = []
    for name, problem in instances():
        if args.case and name not in args.case:
            continue
        bits = 96 if name == "offset" else BITS
        path = folder / (name + ".json")
        if args.make:
            print("Computing", name, flush=True)
            produce(path, problem, args.steps, args.resume, bits)
        proof = read(path)
        need(proof["bits"] == bits and not proof["interval"], "precision or mode")
        ans = verify(problem, proof, bits=bits)
        if not ans["complete"]:
            need(args.make and args.steps >= 0, "incomplete certificate")
            print(name, ans["nodes"]["pending"], "pending. Continue with --resume.")
            complete = False
            continue
        need(ans["exact_choice"], f"{name} exact optimality unresolved")
        report = resources(ans)
        budget = report["compiled"]
        need(budget["runs"], "no compiled run bound")
        cost = ans["log_K"]
        lo, hi = cost["minimum"]
        b = cost["denominator_power"]
        degrees = ans["degrees"]
        row = dict(
            case=name,
            k=problem["k"],
            degree=sum(degrees),
            cap=problem["q"],
            first=degrees[0],
            largest=max(degrees),
            log_low=decimal(lo, b),
            log_high=decimal(hi, b, True),
            K_low=report["chosen"]["K"][0],
            K_high=report["chosen"]["K"][1],
            runs_exact_norms=report["exact_norm_runs"],
            runs_rounded=budget["runs"],
            records=sum(ans["nodes"].values()),
            probes=ans["probe_tuples"],
            bytes=path.stat().st_size,
        )
        print(
            name,
            row["log_low"],
            row["log_high"],
            row["K_high"],
            budget["runs"],
            row["records"],
            row["probes"],
            row["bytes"],
            flush=True,
        )
        rows.append(row)
    if not complete:
        raise SystemExit(2)
    if args.case:
        return
    out = StringIO()
    csv = DictWriter(out, list(rows[0]), lineterminator="\n")
    csv.writeheader()
    csv.writerows(rows)
    data = out.getvalue().encode("utf-8")
    file = folder / "large.csv"
    if args.make:
        write_once(file, out.getvalue())
    need(file.read_bytes() == data, "summary mismatch")
    print("Verified", len(rows), "exact allocations and budgets.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=Path, default=CASES, help="replay named folder")
    parser.add_argument("--make", type=Path, help="generate proofs and summary")
    parser.add_argument("--case", action="append", choices=tuple(n for n, p in instances()))
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--steps", type=int, help="per case, -1 for no limit")
    args = parser.parse_args()
    if not args.make and (args.steps is not None or args.resume):
        parser.error("use --make to set a search limit or resume")
    if args.steps is None:
        args.steps = 500
    if args.steps < -1:
        parser.error("steps must be at least -1")
    study(args)


if __name__ == "__main__":
    main()
