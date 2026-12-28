"""Additional coefficient and basis checks. See checks/run.py for the full proof."""

from pathlib import Path
import argparse
import json
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import identities
import operators
import rows
from pauli import check
import run
import sieve
import branches
import integer
from cells import Cells


def systems(k, mode, group):
    for how, L, y in run.jobs(k, mode, group):
        if how in ("angles", "free", "planes", "sectors"):
            continue
        if how == "reduce":
            y = branches.small(y, L, branches.edges(y))
            if y is None:
                continue
        if how == "double":
            m = Cells(y, True, L)
            yield m, False
            # This one proof step selects the next system to compare.
            live, _, _ = integer.eliminate(m)
            y = branches.small(y, L, set(live))
            if y is None:
                continue
        if how in ("double", "reduce") and y.t >= 0 and sieve.context(y.key)[1]:
            y = branches.rotate(y)
        yield Cells(y, how != "direct", L), how in ("double", "reduce", "dynamic")


def check_one(k, mode, group, key, cache):
    fp = run.digest(run.encode([key, k, mode, [sieve.record(y) for y in group]]))
    if cache:
        path = cache / ("audit-" + str(k) + ".json")
        if path.exists():
            a, b, c = json.loads(path.read_bytes())
            check(a == fp and run.digest(run.encode([a, b])) == c, "cache mismatch")
            return b
    b = [list(rows.verify(m, dynamic)) for m, dynamic in systems(k, mode, group)]
    if cache:
        raw = run.encode([fp, b, run.digest(run.encode([fp, b]))])
        with tempfile.NamedTemporaryFile(dir=cache, delete=False) as f:
            f.write(raw)
        Path(f.name).replace(path)
        check(path.read_bytes() == raw, "audit cache readback")
    return b


def version():
    root = Path(__file__).resolve().parent
    return run.digest(
        run.encode(
            [run.version()]
            + [
                run.digest((root / name).read_bytes())
                for name in ("identities.py", "operators.py", "rows.py", "verify.py")
            ]
        )
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--resume", type=Path)
    parser.add_argument("--groups", type=int, nargs="+")
    args = parser.parse_args()
    if args.resume:
        args.resume.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as folder:
        stamp = version()
        print("Input digest", stamp, flush=True)
        print("Monomial comparisons", identities.run(), flush=True)
        allrows = list(sieve.groups())
        print("Operator coefficients", operators.run(allrows), flush=True)
        print("Geometry", run.build(Path(folder)), flush=True)
        plan = (run.HERE / "plan.txt").read_text().splitlines()
        check(len(plan) == len(allrows) == 129, "groups")
        records = []
        selected = list(range(129)) if args.groups is None else args.groups
        for k in selected:
            check(0 <= k < 129, "index")
            i, g, a, b, t, mode = plan[k].split()
            y = allrows[k][0]
            check([int(u) for u in (i, g, a, b, t)] == [k, *y.key, y.t], "group labels")
            stats = check_one(k, mode, allrows[k], stamp, args.resume)
            records.extend(stats)
            if stats:
                print(k, stats, flush=True)
        check(version() == stamp, "changed source")
        print(
            "All groups" if len(set(selected)) == 129 else "Selected groups",
            len(records),
            "systems",
            sum(w for w, _ in records),
            "equations",
            sum(x for _, x in records),
            "targets",
        )
        print("Record SHA256", run.digest(run.encode(records)))


if __name__ == "__main__":
    main()
