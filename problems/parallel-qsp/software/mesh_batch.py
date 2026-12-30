#!/usr/bin/env python3
"""Replay the complete angular tradeoff curves on the 34 marker cases."""

from argparse import ArgumentParser
from csv import DictWriter
from io import StringIO
from pathlib import Path

from bench import key
from marker_batch import cases
from mesh_check import check
from reserve_batch import instance
from solve import save
from verify import coefficients, read, require


def decimal(t, scale, upper=False):
    n, r = divmod(10**10 * t, scale)
    a, b = divmod(n + int(upper and r > 0), 10**10)
    return f"{a}.{b:010d}"


def replay(root, folder, build=False):
    buf = StringIO()
    w = DictWriter(
        buf,
        fieldnames=("case", "degree", "max_roots", "g_lower", "g_upper", "regime"),
        lineterminator="\n",
    )
    w.writeheader()
    if build:
        folder.mkdir(parents=True, exist_ok=True)
    for case in cases(root):
        name = key(case)
        p, _ = instance(case)
        path = folder / (name + ".json")
        if build and not path.exists():
            from mesh import solve

            core = read(root / "joins" / path.name)["core"]
            require(
                coefficients(p) == coefficients(core["polynomial"]),
                "input disagreement",
            )
            save(solve(p, core["roots"]), path)
        scale, rows = check(read(path), p)
        for j, (lo, hi) in enumerate(rows):
            regime = (
                "mesh" if hi <= scale else ("fallback" if lo >= scale else "undecided")
            )
            w.writerow(
                {
                    "case": name,
                    "degree": len(p) - 1,
                    "max_roots": j,
                    "g_lower": decimal(lo, scale),
                    "g_upper": decimal(hi, scale, True),
                    "regime": regime,
                }
            )
        print(name, "all", len(rows), "budgets verified", flush=True)
    output = folder / "certified.csv"
    data = buf.getvalue().encode()
    if build and not output.exists():
        output.write_bytes(data)
    require(output.read_bytes() == data, "mesh table mismatch")


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("folder", type=Path)
    a.add_argument("--build", action="store_true")
    args = a.parse_args()
    replay(Path(__file__).resolve().parent.parent, args.folder, args.build)
