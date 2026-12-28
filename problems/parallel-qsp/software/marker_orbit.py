#!/usr/bin/env python3
"""Propose and independently verify overlapping and disjoint marker chains.

Use a step and an advance from a numerical rotation estimate. A rejected
proposal is inconclusive. The reader needs no guess about the period.
"""
from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from math import pi, cosh, cos, sqrt, e
from pathlib import Path
import json

from marker_orbit_check import check, read

N = 10**10
# Name, advance, step count, parameter bounds, phases in turns.
CASES = (
    ("one", 1, 1, "1.2", "2.301", "1/2", "0"),
    ("seven-eighths", 8, 7, "2.576", "2.601", "1/2", "0"),
    ("six-sevenths", 7, 6, "2.649", "2.685", "0", "17/48"),
    ("chebyshev", 439, 372, "2.7182818184", "2.7182818385", "0", "1/4"),
    ("five-sixths", 6, 5, "2.758", "2.816", "1/2", "0"),
    ("four-fifths", 5, 4, "2.936", "3.035", "0", "1/3"),
    ("three-quarters", 4, 3, "3.268", "3.468", "1/2", "0"),
    ("five-sevenths", 7, 5, "3.709", "3.777", "1/2", "0"),
    ("two-thirds", 3, 2, "4.056", "4.609", "0", "1/4"),
    ("three-fifths", 5, 3, "5.546", "5.82", "1/2", "0"),
    ("half", 2, 1, "7.63", "11.54", "1/2", "0"),
)


def radius(t, forward, level):
    def below(pos, a):
        u = (pos+N//2) % N - N//2
        if a < abs(u):
            return True
        return cosh((2*pi/N)*sqrt(a*a-u*u))-cos((2*pi/N)*u) < 2*level*level

    low, high = 0, 5*N//4
    while low+1 < high:
        a = (low+high)//2
        if below(t+forward*a, a):
            low = a
        else:
            high = a
    return low


def propose(level, steps, start, delta):
    t = round(N*Q(start))
    a = radius(t, 0, level)
    rows = [[t, a]]
    for _ in range(1, steps):
        t += a+delta
        a = radius(t, 1, level)
        t += a
        rows.append([t, a])
    return rows


def grid(x):
    v = Q(x)*N
    if v.denominator != 1:
        raise ValueError("parameter must lie on the stated grid")
    return int(v)


def create(name, k, l, left, right, cover_start, pack_start):
    lo, hi = grid(left), grid(right)
    at_e = name == "chebyshev"
    # The two long chains use the same proposed radii as the paper.
    job = {"format": "pqsp-orbit-1", "lower": lo, "upper": hi,
           "advance": k, "steps": l,
           "cover": propose(e if at_e else lo/N, l, cover_start, -1000),
           "pack": propose(e if at_e else hi/N, l, pack_start, 1000)}
    check(job, at_e)
    return job


def batch(folder, build=False):
    if build:
        folder.mkdir(parents=True, exist_ok=True)
    buf = StringIO()
    table = DictWriter(buf, fieldnames=("name", "lower", "upper", "density",
                                       "cover_slack", "pack_slack", "steps"),
                       lineterminator="\n")
    table.writeheader()
    for case in CASES:
        name, k, l, lo, hi, _, _ = case
        f = folder / (name+".json")
        if build and not f.exists():
            data = create(*case)
            # An interrupted write cannot replace an earlier verified case.
            tmp = folder / (name+".tmp")
            tmp.write_text(json.dumps(data, separators=(",", ":"))+"\n", encoding="utf8")
            tmp.replace(f)
        row = check(read(f), name == "chebyshev")
        if (row["density"], row["lower"], row["upper"]) != (Q(l, k), Q(lo), Q(hi)):
            raise ValueError("certificate covers a different case")
        table.writerow(dict(name=name, **row))
    path = folder / "certified.csv"
    expected = buf.getvalue().encode()
    if build and not path.exists():
        path.write_bytes(expected)
    if path.read_bytes() != expected:
        raise ValueError("table disagrees with proofs")
    return buf.getvalue()


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("--build", action="store_true")
    args = p.parse_args()
    print(batch(args.directory, args.build), end="")


if __name__ == "__main__":
    main()
