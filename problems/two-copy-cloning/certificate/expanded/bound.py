#!/usr/bin/env python3
"""Full replay of the projected comparison, including the ordinary squares.

Run from the repository checkout with Python 3.10+ and a C++17 compiler.
The optional partial replays print which inputs have been assumed.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / "base.py"))
LEDGER = BASE["L"]
check = LEDGER["CHECK"]
FEES = run_path(str(HERE / "debits.py"))
P = run_path(str(HERE / "projection.py"))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--from-ledger", action="store_true",
                   help="assume the supplied base ledger")
    p.add_argument("--assume-pivots", action="store_true",
                   help="assume positivity of the six debited matrices")
    p.add_argument("--reverse", action="store_true",
                   help="test positive definiteness in two elimination orders")
    p.add_argument("--python-squares", action="store_true",
                   help="replace the ordinary square accumulator by Python integers")
    a = p.parse_args()
    check(not (a.reverse and a.assume_pivots), "incompatible pivot options")
    check(not (a.python_squares and a.from_ledger), "incompatible ledger options")
    doc = LEDGER["read_source"]()
    tags = LEDGER["labels"](doc)
    if a.from_ledger:
        print("Assuming the supplied base ledger.", flush=True)
        raw = LEDGER["supplied"]()
    else:
        BASE["SIZE"]["size"](doc)
        raw = BASE["expand"](doc, tags, a.python_squares)
    out = Counter({tag: x*P["L"]**2
                   for tag, x in zip(tags, LEDGER["validate"](raw), strict=True)})
    if a.assume_pivots:
        print("Assuming positivity of the six debited matrices.", flush=True)
        fees = FEES["by_orbit"](FEES["data"](doc))
    else:
        fees = FEES["verify"](doc, a.reverse)
    z, slope = P["additions"](FEES["data"](doc), fees, P["read"]())
    out.update(z)
    known = set(tags)
    check(all(t in known or not v for t, v in out.items()), "additional moment")
    rank = LEDGER["WORDS"]["eliminate"](out, tags)
    check(rank == 278392, "rotation rank")
    P["compare"](out, slope)


if __name__ == "__main__":
    main()
