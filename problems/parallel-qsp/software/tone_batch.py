#!/usr/bin/env python3
"""Replay both serial budgets and the two constructive word schedules."""

from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path

from comb_check import trials
from solve import save
from tone_check import check
from verify import read, require

FREQUENCIES = (64, 96, 128, 192, 256, 384, 512, 768, 1024, 2048, 4096)


def outward(q, lower):
    h = 10**8
    t = (q * h) // 1 if lower else -((-q * h) // 1)
    return f"{t // h}.{t % h:08d}"


def row(v):
    b = v["b"]
    result = {
        "frequency": v["frequency"],
        "degree": 4 * b,
        "depth": b,
        "N": v["n"],
        "uniform_error_hi": outward(v["bias"], False),
        "direct_trials": trials(Q(1)),
        "direct_W": b + 1,
    }
    for k, low in (
        ("standard", True),
        ("relaxed", True),
        ("fold", False),
        ("appendix", False),
    ):
        a, w = v[k]
        tag = "lo" if low else "hi"
        result[k + "_A_" + tag] = outward(a, low)
        result[k + "_trials_" + tag] = trials(a)
        result[k + "_W_" + tag] = outward(w, low)
    return result


def replay(folder, build=False):
    buf = StringIO()
    if build:
        folder.mkdir(parents=True, exist_ok=True)
    for i, f in enumerate(FREQUENCIES):
        path = folder / f"tone-{f}.json"
        if build and not path.exists():
            from tone import solve

            save(solve(f), path)
        entry = row(check(read(path), f))
        if not i:
            w = DictWriter(buf, list(entry), lineterminator="\n")
            w.writeheader()
        w.writerow(entry)
        print(
            f,
            "certified",
            entry["standard_trials_lo"],
            entry["relaxed_trials_lo"],
            flush=True,
        )
    target = folder / "certified.csv"
    data = buf.getvalue().encode()
    if build and not target.exists():
        target.write_bytes(data)
    require(target.read_bytes() == data, "tone table mismatch")


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("folder", type=Path)
    a.add_argument("--build", action="store_true")
    args = a.parse_args()
    replay(args.folder, args.build)
