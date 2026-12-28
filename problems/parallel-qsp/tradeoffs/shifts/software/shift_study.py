"""Exact small searches and larger examples. Rerun --make to check and resume."""

import csv
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path

from extrema import canonical, load, require, save
from shift import solve
from shift_check import verify


def uniform(n):
    return [[str(Q(2 * i + 1, 2 * n)), str(Q(1, 4 * n))] for i in range(n)]


def cases():
    for b in [1, 2, 3, 4]:
        yield "line-" + str(b), dict(sites=uniform(7), h=1, d=3, b=b)
    for h in [1, 2, 3]:
        z = [
            ["1/16", "1/10"],
            ["1/6", "1/38"],
            ["11/40", "1/15"],
            ["2/5", "1/29"],
            ["5/8", "1/18"],
            ["4/5", "1/24"],
            ["9/10", "1/25"],
        ]
        yield "unequal-" + str(h), dict(sites=z, h=h, d=2, b=5)
    yield "repeat", dict(sites=[["-1/3", 0]] * 6, h=2, d=2, b=4)
    yield "edge", dict(sites=[[str(Q(-j, 21)), 0] for j in range(1, 8)], h=7, d=0, b=7)
    for n in (24, 48):
        yield "large-" + str(n), dict(sites=uniform(n), h=1, d=n // 2, b=n // 2)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--make", action="store_true")
    ap.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parents[1] / "cases"
    )
    a = ap.parse_args()
    if a.make:
        a.root.mkdir(parents=True, exist_ok=True)
    buf = StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(
        [
            "case",
            "N",
            "h",
            "d",
            "effective",
            "packing_squared",
            "words",
            "separated",
            "lo",
            "hi",
            "local_hi",
        ]
    )
    count = 0
    for name, inp in cases():
        full = len(inp["sites"]) <= 9
        src = a.root / (name + ".json")
        if a.make and not src.exists():
            save(src, inp)
        require(canonical(load(src)) == canonical(inp), name + " input")
        results = {}
        for trial in [False, True] if full else [False]:
            file = a.root / (name + (".proof.json" if trial else ".local.json"))
            if a.make and not file.exists():
                save(file, solve(inp, trial))
            proof = load(file)
            results[trial] = verify(inp, proof, trial)
            require(proof["bits"] == 36, name + " precision")
        r = results[full]
        count += r.get("words", 0)
        out.writerow(
            [
                name,
                len(inp["sites"]),
                inp["h"],
                inp["d"],
                r["effective_budget"],
                r["packing_squared"],
                r.get("words", ""),
                r.get("separated", ""),
                *r.get("optimum", r["range_squared"]),
                results[False]["range_squared"][1],
            ]
        )
        print(name, r.get("words", "local"), r["range_squared"], flush=True)
        if name == "line-3":
            for key in ("upper", "packing_squared", "range_squared", "global"):
                broken = deepcopy(proof)
                if key == "upper":
                    broken[key][1] = broken[key][0]
                elif key == "global":
                    broken[key]["words"] += 1
                elif key == "range_squared":
                    broken[key][1] += 1
                else:
                    broken[key] = "1"
                try:
                    verify(inp, broken, True)
                except ValueError:
                    continue
                raise RuntimeError("bad proof accepted")
    table = a.root / "shifts.csv"
    if a.make and not table.exists():
        with table.open("x") as f:
            f.write(buf.getvalue())
    require(table.read_bytes() == buf.getvalue().encode(), "table mismatch")
    print("Verified", count, "sign choices and rejected four altered records.")


if __name__ == "__main__":
    main()
