"""Check all budget profiles and their tables. With --make fill missing files only."""

import csv
from argparse import ArgumentParser
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path

from profile_check import PLACES, cover, decimal, outward, read, require
from profile_curve import segments
from profile_tests import tests


def create(path, text):
    with path.open("x", encoding="ascii", newline="") as out:
        out.write(text)


def check_csv(path, rows, make):
    buffer = StringIO()
    csv.writer(buffer, lineterminator="\n").writerows(rows)
    text = buffer.getvalue()
    if make and not path.exists():
        create(path, text)
    require(path.read_bytes() == text.encode("ascii"), "drift in " + path.name)


def unique_rounding(lo, hi):
    require(round(lo, 6) == round(hi, 6), "ambiguous rounding")
    return decimal(round(lo, 6), 6)


def corner_row(m, r, segment):
    s = segment
    result = [m, r]
    for x, dx in ((s.t, s.dt), (s.height, s.dh), (-s.penalty, s.dp)):
        result.extend(map(decimal, outward(x - dx, x + dx, PLACES)))
    return result


def run(folder, make):
    if make:
        folder.mkdir(parents=True, exist_ok=True)
    study = [["m", "t", "lower", "upper"]]
    corners = [
        [
            "m",
            "r",
            "t_lower",
            "t_upper",
            "value_lower",
            "value_upper",
            "slope_lower",
            "slope_upper",
        ]
    ]
    worst = Q(0)
    print("m   first corner   Phi(1/2)   Phi(1)   Phi(2)   plateau start")
    for m in range(2, 13):
        pieces = segments(m)
        require(len(pieces) == m - 1, "missing piece")
        for r, s in enumerate(pieces, 2):
            corners.append(corner_row(m, r, s))
        grid = sorted({Q(i, 4) for i in range(21)} | {round(s.t, 14) for s in pieces})
        require(len(grid) == 21 + len(pieces), "coincident samples")
        path = folder / f"m{m:02d}.jsonl"
        if make and not path.exists():
            from profile_solve import solve

            create(path, "".join(solve(m, t) for t in grid))
        points = read(m, path)
        require([p.t for p in points] == grid, "incorrect grid in " + path.name)
        worst = max(worst, cover(m, points))
        for p in points:
            study.append([m, decimal(p.t, 14), decimal(p.lower), decimal(p.upper)])
        selected = [
            unique_rounding(p.lower, p.upper) for p in points if p.t in (Q(1, 2), 1, 2)
        ]
        first, last = pieces[0], pieces[-1]
        print(
            m,
            unique_rounding(first.t - first.dt, first.t + first.dt),
            *selected,
            unique_rounding(last.t - last.dt, last.t + last.dt),
        )
    require(worst <= Q(5, 10**15), "published interpolation bound exceeded")
    check_csv(folder / "study.csv", study, make)
    check_csv(folder / "corners.csv", corners, make)
    print(f"Verified {len(study) - 1} rational samples and {len(corners) - 1} corners.")
    print("Uniform interpolation error at most", decimal(outward(0, worst, PLACES)[1]))
    tests(folder)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parents[1] / "cases"
    )
    cli.add_argument("--make", action="store_true")
    args = cli.parse_args()
    run(args.root, args.make)
