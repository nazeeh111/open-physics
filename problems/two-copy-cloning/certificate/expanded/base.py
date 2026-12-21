#!/usr/bin/env python3
"""Regenerate the base ledger, without the projection terms.

Run base.py to regenerate every signed coefficient, check the integer
sizes and perform the infinitesimal rotation elimination. Use bound.py
for the stronger bound with the projected terms.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory
import os

HERE = Path(__file__).resolve().parent
L = run_path(str(HERE / "ledger.py"))
V, BASE, check = L["WORDS"], L["CORE"], L["CHECK"]
SIZE = run_path(str(HERE / 'size.py'))


def table(f, tags, blocks):
    print(len(tags), file=f)
    for x, y, a, b in tags:
        check(len(a)+len(b) <= 8, "long tag")
        print(x, y, len(a), len(b), *a, *b, file=f)
    print(len(blocks), file=f)
    for desc, coeff in blocks:
        n, r = len(coeff), len(coeff[0])
        check(0 < n <= 4096 and 0 < r <= 4096, "height or width")
        print(n, r, file=f)
        for (word, i, j), row in zip(desc, coeff, strict=True):
            x, a, b = V["checked_row"](word)
            check(0 <= V["integer"](i) < 4 and 0 <= V["integer"](j) < 4,
                  "axis index")
            check(len(row) == r and len(a)+len(b) <= 4, "factor row")
            check(all(type(u) is int and abs(u) < 2**44 for u in row), "factor entry")
            print(x, i, j, len(a), len(b), *a, *b, *row, file=f)


def ordinary(tags, blocks):
    # Exact signed 128-bit accumulation. Keep overflow traps and assertions.
    with TemporaryDirectory() as tmp:
        program = Path(tmp) / "orbit"
        run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-ftrapv",
             str(HERE.parent / "extended/orbit.cpp"), "-o", str(program)], check=True)
        path = Path(tmp) / "rows"
        with path.open("w", encoding="ascii") as f:
            table(f, tags, blocks)
        with path.open("rb") as f:
            raw = run([str(program)], stdin=f, stdout=-1, check=True).stdout
    return Counter(dict(zip(tags, map(int, raw.splitlines()), strict=True)))


def expand(doc, tags, python=False):
    if python:
        out = Counter()
        for j, block in enumerate(doc["squares"]):
            V["squares"](out, block)
            print("Ordinary block", j+1, len(out), flush=True)
    else:
        out = ordinary(tags, doc["squares"])
    for x, y in product(range(4), repeat=2):
        BASE["emit"](out, x, y, (), (), L["D"]**2)
    for j, block in enumerate(doc["centers"]):
        BASE["middle"](out, block)
        print("Projected block", j+1, flush=True)
    for block in doc["variations"]:
        BASE["variation"](out, block)
    for block in doc["joint"]:
        BASE["joint"](out, block)
        print("Joint block", *block[:2], flush=True)
    for row in doc["equations"]:
        BASE["equation"](out, row)
    known = set(tags)
    check(all(v == 0 or t in known for t, v in out.items()), "incomplete support")
    raw = "".join(str(out[k])+"\n" for k in tags).encode("ascii")
    check(raw == L["supplied"](), "regenerated ledger")
    print("Regenerated all coefficients from the integer factors.", flush=True)
    return raw


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--python-squares", action="store_true",
                   help="use unlimited Python integers for the six ordinary blocks")
    a = p.parse_args()
    doc = L["read_source"]()
    SIZE["size"](doc)
    tags = L["labels"](doc)
    raw = expand(doc, tags, a.python_squares)
    L["reduce_ledger"](tags, raw)


if __name__ == "__main__":
    main()
