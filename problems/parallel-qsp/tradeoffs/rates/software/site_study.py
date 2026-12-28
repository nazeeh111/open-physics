"""Regenerate and replay the three-site table. Existing proofs are checked on resume."""

import csv
from argparse import ArgumentParser
from copy import deepcopy
from io import StringIO
from pathlib import Path

from extrema import canonical, load, require, save
from three import solve
from three_check import verify

# Each input is (width, degree per slot, [(real,imaginary,multiplicity)], full search).
DATA = {
    "equal": (3, 4, [[0, 0, 4], [-1, 0, 4], [1, 0, 4]], True),
    "degree-eight": (2, 2, [["-12/25", 0, 3], ["9/10", 0, 1]], True),
    "edge": (4, 3, [[-1, 0, 2], ["1/5", 0, 10]], True),
    "split": (4, 5, [["1/3", 0, 12], ["9/10", 0, 5], ["-11/12", 0, 3]], True),
    "high": (4, 5, [["2/7", "3/4", 9], ["-3/5", "1/10", 7], ["8/9", "1/5", 4]], True),
    "pair": (6, 2, [[-1, 0, 4], ["19/20", "1/100", 5], [0, 0, 3]], True),
    "opposite": (4, 12, [[0, 0, 44], [-1, 0, 2], [1, 0, 2]], True),
    "one-end": (4, 12, [["1/8", 0, 44], ["-99/100", 0, 2], [-1, 0, 2]], True),
    "skew": (3, 12, [["-1/10", "1/100", 29], [1, 0, 4], ["-9/10", 0, 3]], True),
    "close": (5, 7, [[0, 0, 29], ["97/100", "1/100", 4], ["99/100", "1/200", 2]], True),
    "long": (16, 32, [[0, 0, 496], [-1, 0, 8], [1, 0, 8]], False),
    "steep": (12, 40, [["1/32", 0, 474], ["-999/1000", 0, 3], [-1, 0, 3]], False),
}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--make", action="store_true")
    parser.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parents[1] / "cases"
    )
    args = parser.parse_args()
    if args.make:
        args.root.mkdir(exist_ok=True, parents=True)
    buf = StringIO()
    out = csv.writer(buf, lineterminator="\n")
    names = ("continue", "restart", "stride", "block")
    out.writerow(
        ["case", "k", "q", "tables", "rule", "choice", *names, "optimal_lo", "optimal_hi"]
    )
    total = 0
    for name, (k, q, rows, small) in DATA.items():
        inp = {"k": k, "q": q, "sites": rows}
        src = args.root / (name + ".json")
        target = args.root / (name + ".proof.json")
        if args.make and not src.exists():
            save(src, inp)
        require(canonical(inp) == canonical(load(src)), name + " input changed")
        if args.make and not target.exists():
            save(target, solve(inp, bits=40, search=small))
        proof = load(target)
        results = verify(inp, proof, small)
        require(proof["bits"] == 40, name + " precision")
        total += results.get("tables", 0)
        values = [results["squared"].get(j, ["", ""])[1] for j in names]
        out.writerow(
            [
                name,
                k,
                q,
                results.get("tables", ""),
                results["prescription"],
                results["choice"],
                *values,
                *results.get("optimum", ["", ""]),
            ]
        )
        print(name, results.get("tables", "restricted"), values[:2], flush=True)
        if name == "split":
            for kind in ("degree", "claim", "tables", "choice"):
                broken = deepcopy(proof)
                if kind == "degree":
                    broken["allocations"]["continue"]["rows"][0][0] += 1
                elif kind == "claim":
                    broken["allocations"]["stride"]["squared"][0] += 1
                elif kind == "tables":
                    broken["tables"] += 1
                else:
                    broken["choice"] = "none"
                try:
                    verify(inp, broken, True)
                except ValueError:
                    continue
                raise RuntimeError("mutation accepted " + kind)
    table = args.root / "three.csv"
    if args.make and not table.exists():
        with table.open("x") as f:
            f.write(buf.getvalue())
    require(table.read_bytes() == buf.getvalue().encode(), "table mismatch")
    print(
        "Verified",
        len(DATA),
        "cases and",
        total,
        "feasible count tables. Four changes rejected.",
    )


if __name__ == "__main__":
    main()
