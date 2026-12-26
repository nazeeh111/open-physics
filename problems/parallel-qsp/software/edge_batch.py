#!/usr/bin/env python3
"""Verify the six-root example and rational instances of the two-endpoint construction."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import csv
import io

from profiles_check import check
from verify import read, require
from replay import interval


SIX = [[v, 0, 1] for v in ("-95527/100000", "-479/1000", "-2913/10000",
                            "2913/10000", "479/1000", "95527/100000")]
SIZES = (16, 31, 64, 127, 256, 511, 1024)


def edge(n):
    # Fix exact rational inputs. These decimal surrogates do not define the theorem.
    target = 2*n*Q("0.301194211912202")/Q("0.216915471256167")
    base = 1 << 44
    lo, hi = 0, base
    while hi-lo > 1:
        a = (lo+hi)//2
        if (base+a)**(n-3)*target.denominator < (base-a)**(n-3)*target.numerator:
            lo = a
        else:
            hi = a
    return [[str(Q(lo, base)), 0, n-3],
            [str(-1+Q("0.147283932748766")/n), 0, 1],
            [str(-1+Q("1.472770771447129")/n), 0, 1],
            [str(1-Q(1, 5*n)), 0, 1]]


def run(folder, build):
    if build:
        from profiles import solve
        from solve import save
        folder.mkdir(exist_ok=True, parents=True)
    require(read(folder/"six-types.json") == SIX, "changed six-root list")
    six = check(read(folder/"six-check.json"), SIX, 2, 56)
    lo, hi = six["squared"]
    require(six["exact"] and Q("69.43218877588") < lo <= hi < Q("69.43218877590"),
            "six-root optimum not established")
    rows = []
    for n in SIZES:
        path = folder/f"edge-{n}.json"
        series = edge(n)
        if build and not path.exists():
            doc = solve(series, 2, 36)
            check(doc, series, 2, 36)
            save(doc, path)
        doc = read(path)
        result = check(doc, series, 2, 36)
        require(result["exact"], "uncertified winner")
        a, b = result["squared"]
        row = dict(D=n, degree=2*n, exact=result["exact"])
        interval(row, "K2", (a, b))
        interval(row, "K2_over_D", (a/n, b/n))
        rows.append(row)
        print(row, flush=True)
    buf = io.StringIO()
    writer = csv.DictWriter(buf, list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    dest = folder/"edges.csv"
    if build:
        dest.write_bytes(buf.getvalue().encode())
    require(dest.read_bytes() == buf.getvalue().encode(), "changed table")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument("--build", action="store_true")
    a = p.parse_args()
    run(a.folder, a.build)
