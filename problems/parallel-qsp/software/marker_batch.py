#!/usr/bin/env python3
"""Verify the exact number of markers on each of the 34 existing inputs."""

from argparse import ArgumentParser
from csv import DictWriter
from io import StringIO
from pathlib import Path

from bench import key, suite
from join_batch import LARGER
from markers_check import check
from reserve_batch import instance
from verify import read, require


def cases(root):
    development = [case for case in suite() if case[2] == 2]
    held = [tuple(c) for c in read(root / "reserves" / "validation-cases.json")]
    result = development + held + list(LARGER)
    require(len(result) == len(set(result)) == 34, "unexpected cohort")
    return result


def replay(root, folder, build=False):
    buf = StringIO()
    w = DictWriter(
        buf,
        fieldnames=("case", "degree", "markers", "boxes", "proof_bytes"),
        lineterminator="\n",
    )
    w.writeheader()
    if build:
        folder.mkdir(parents=True, exist_ok=True)
    for case in cases(root):
        name = key(case)
        p, _ = instance(case)
        core = read(root / "joins" / (name + ".json"))["core"]
        path = folder / (name + ".json")
        if build and not path.exists():
            from markers import solve

            solve(core, path, p)
        info = check(core, read(path), p, True)
        row = dict(
            case=name,
            degree=len(p) - 1,
            markers=info["lower"],
            boxes=info["boxes"],
            proof_bytes=path.stat().st_size,
        )
        print(
            name,
            "markers",
            row["markers"],
            "intervals checked",
            row["boxes"],
            flush=True,
        )
        w.writerow(row)
    output = folder / "certified.csv"
    data = buf.getvalue().encode()
    if build and not output.exists():
        output.write_bytes(data)
    require(output.read_bytes() == data, "marker table mismatch")


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("folder", type=Path)
    a.add_argument("--build", action="store_true")
    args = a.parse_args()
    replay(Path(__file__).resolve().parent.parent, args.folder, args.build)
