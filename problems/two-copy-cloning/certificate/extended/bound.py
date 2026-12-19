#!/usr/bin/env python3
"""Full replay of the extended bound, using integer factors and exact fractions.

Default: rebuild the entire ledger and compare its bytes, perform the
rotation elimination, verify the signed diagonal and the new Gram square,
and check the rational comparison. The two partial replay options below
are explicitly conditional. Requires Python 3.10+ and GCC or Clang.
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
PAY = run_path(str(HERE / "debits.py"))
CORR = run_path(str(HERE / "correction.py"))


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
             str(HERE / "orbit.cpp"), "-o", str(program)], check=True)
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
    g = p.add_mutually_exclusive_group()
    g.add_argument("--from-ledger", action="store_true",
                   help="assume the ledger, start at the rotation calculation")
    g.add_argument("--from-totals", action="store_true",
                   help="assume the ledger and elimination, start at the two corrections")
    p.add_argument("--python-squares", action="store_true",
                   help="use unlimited Python integers for the six ordinary blocks")
    p.add_argument("--reverse", action="store_true",
                   help="check the six comparisons in both elimination orders")
    a = p.parse_args()
    doc = L["read_source"]()
    if a.from_totals:
        print("Conditional replay from the reduced coefficients.", flush=True)
        diag, large, small = L["DIAG"], L["read_large"](), L["TAIL"]
    else:
        tags = L["labels"](doc)
        if a.from_ledger:
            print("Conditional replay from the signed ledger.", flush=True)
            raw = L["supplied"]()
        else:
            raw = expand(doc, tags, a.python_squares)
        diag, large, small = L["reduce_ledger"](tags, raw)
    fees = PAY["verify"](doc, a.reverse)
    inc, rem = CORR["correction"](large, small)
    CORR["final"](diag, inc, rem, fees, CORR["projection"](doc))


if __name__ == "__main__":
    main()
