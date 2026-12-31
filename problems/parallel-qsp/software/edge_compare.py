"""Compare the slope certificates with the earlier triangle and integer solvers."""

import os
from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from tempfile import NamedTemporaryFile

from edge_check import read, require, verify
from edge_suite import record

TRIANGLES = tuple("one-" + str(q) for q in (2, 4, 16, 64, 256, 1024, 8192, 1 << 80))
GENERAL = (
    "one-4",
    "one-16",
    "lattice-2-11",
    "lattice-4-11",
    "lattice-4-31",
    "perturbed",
)


def compare(root, solver, build=False, steps=250):
    if solver == "triangle":
        import json

        from triangle_check import verify as check

        def dump(doc):
            return json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n"

        cases = TRIANGLES
    else:
        from price_check import dump
        from price_check import verify as check

        cases = GENERAL
    folder = root / solver
    if build:
        folder.mkdir(exist_ok=True)
    out = StringIO()
    names = [
        "case",
        "bits",
        "exact",
        "log_low",
        "log_high",
        "proof_bytes",
        "slope_bytes",
        "slope_exact",
        "row_excluded",
    ]
    table = DictWriter(out, names, lineterminator="\n")
    table.writeheader()
    pending = []
    for name in cases:
        inp = read(root / (name + ".input.json"))
        cert = root / (name + ".proof.json")
        d = inp["den"]
        q = sum(m for a, m in inp["slopes"] if a > 0)
        case = {
            "k": 2,
            "q": q,
            "quadratics": [[str(Q(-d, a)), 0, m] for a, m in inp["slopes"]],
        }
        ours = verify(inp, read(cert))
        path = folder / (name + ".json")
        old = path.read_bytes() if path.exists() else None
        bits = max(48, q.bit_length() + 44)
        previous = read(path) if old else None
        report = check(case, previous, bits=bits) if previous is not None else None
        if build and (not report or not report["complete"]):
            if solver == "triangle":
                from triangle import solve

                candidate = solve(case, bits, previous=previous, steps=steps)
            else:
                from price_solve import Search

                candidate = Search(case, bits, previous).run(steps)
            check(case, candidate, bits=bits)
            temp = None
            try:
                with NamedTemporaryFile(dir=folder, delete=False) as f:
                    temp = Path(f.name)
                    f.write(dump(candidate).encode())
                check(case, read(temp), bits=bits)
                if old is None:
                    os.link(temp, path)
                else:
                    require(path.read_bytes() == old, "changed checkpoint")
                    os.replace(temp, path)
            finally:
                if temp is not None:
                    temp.unlink(missing_ok=True)
            report = check(case, read(path), bits=bits)
        require(report is not None, "missing comparison")
        if not report["complete"]:
            pending.append(name)
            print(name, "unfinished, repeat --build", flush=True)
            continue
        K = report["log_K"]
        lo, hi = (Q(u, 1 << K["denominator_power"]) for u in K["minimum"])
        L, U = map(Q, ours["log_min"])
        require(max(L, lo) <= min(U, hi), "incompatible optimum bounds")
        row = (
            name,
            bits,
            report["exact_choice"],
            lo,
            hi,
            path.stat().st_size,
            cert.stat().st_size,
            ours["exact_choice"],
            sum(Q(z[0]) for z in ours["log_norms"]) > hi,
        )
        print(name, bits, report["exact_choice"], row[-3:], flush=True)
        table.writerow(dict(zip(names, row, strict=True)))
    require(not pending, "unfinished " + str(pending))
    record(folder / "bounds.csv", out.getvalue().encode(), build)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("solver", choices=["triangle", "general"])
    p.add_argument("--build", action="store_true")
    p.add_argument("--steps", type=int, default=250)
    a = p.parse_args()
    compare(a.root, a.solver, a.build, a.steps)
