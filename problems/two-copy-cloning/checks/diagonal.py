#!/usr/bin/env python3
"""Diagonal improvement of the two-copy variational certificate.

Run from any working directory. Requires Python 3.10+ and GCC or Clang
with 128-bit integers. Only the Python standard library is used.
The default checks the new proof given the residual totals in reprice.py.
For a replay of those totals see the certificate README.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
import gzip
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CERT = HERE.parent / "certificate"
PRIMARY = "a3732160d3f8fa6017499caba5b90ab5c046cc9108e8339e4396de67d8b83343"
PAYMENTS = "fb481b14e8fe61976e861808b89c9263442e703037095d6ced8dc2315bcfae0b"
ORDERS = [1272, 1444, 1394, 362, 262, 26]
DEBITS = (28307912605991398660608, 33235533033344051447808)
UPPER = F(24433219335668852547707044310901901, 42499999609000000000000000000000000)
SECOND = F(2931986320361770910688328362573983, 5099999953080000000000000000000000)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read(path, digest):
    raw = path.read_bytes()
    check(sha256(raw).hexdigest() == digest, path.name+" digest")
    return json.loads(gzip.decompress(raw))


def inputs():
    doc = read(CERT / "variational.json.gz", PRIMARY)
    pay = read(HERE / "diagonal.json.gz", PAYMENTS)
    check(doc["scale"] == 10**14, "scale")
    data = []
    for (desc, rows), part, n in zip(doc["squares"], pay, ORDERS, strict=True):
        check(len(desc) == len(rows) == len(part) == n, "block size")
        check(all(len(row) == n for row in rows), "column count")
        for z, k in part:
            check(type(z) is int and type(k) is int and 0 < k <= 65536, "integer pair")
        data.append((desc, rows, part))
    return data


def switched(row):
    x, a, b = row

    def flip(w):
        return tuple(16*(0, 2, 1, 3)[d//16]
                     + 4*(d % 4) + (d//4 % 4) for d in w)

    return (0, 2, 1, 3)[x], flip(a), flip(b)


def axis_frame():
    # The three coordinates below are indexed from 0 in code.
    group = list(permutations(range(3)))

    def weights(p):
        sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        return (1, 3*int(p[0] == 0)-1, int(p[1] == 0)-int(p[2] == 0), sign)

    c = (1, 1, 3, 1)
    for g in group:
        total = sum(d*x*y for p in group
                    for d, x, y in zip(c, weights(p), weights(tuple(p[i] for i in g))))
        check(total == 36*int(g == (0, 1, 2)), "axis autocorrelation")
    return c


def frame(data):
    # A second orientation of each unequal type is supplied by copy exchange.
    parts = defaultdict(Counter)
    types = (0, 1, 1, 2)
    for desc, _, fees in data:
        for ((x, a, b), i, j), (z, k) in zip(desc, fees, strict=True):
            row = (x, tuple(a), tuple(b))
            value = z*k
            if types[i] != types[j]:
                check(value % 2 == 0, "exchange parity")
                value //= 2
                parts[switched(row)][j, i] += value
            parts[row][i, j] += value
    c = axis_frame()
    check(len(parts) == 1272, "representative count")
    out = [0, 0]
    for (x, a, b), v in parts.items():
        def active(place):
            axes = {(r//place) % 4 for r in a+b} - {0}
            if not axes:
                return (0,)
            if len(axes) == 1:
                check(axes == {1}, "first axis")
                return (0, 1)
            return range(4)
        u = v[0, 0]
        for i in active(4):
            for j in active(1):
                check(v[i, j] == c[i]*c[j]*u, "incomplete product")
        out[int(x in (1, 2))] += 4*36**2*u
    check(tuple(out) == DEBITS, "frame totals")
    print("Frame totals", *out, flush=True)
    return tuple(out)


def direct(data):
    # Expand all relative rotations, without using the product identity.
    v = run_path(str(CERT / "verify.py"))
    ledger = Counter()
    for desc, _, fees in data:
        for (u, i, j), (z, k) in zip(desc, fees, strict=True):
            a = v["checked_row"](u)
            for b, w in v["relative_orbit"](a, i, j, i, j):
                key, sign = v["entry"](a, b)
                if sign:
                    ledger[key] += 4*z*k*sign*w
    remaining = {k: h for k, h in ledger.items() if h}
    check(remaining == {(i, i, (), ()): z for i, z in enumerate(DEBITS)}, "direct totals")
    print("Only the two squared norms remain after direct expansion.", flush=True)


def encoded(xs):
    seq = array("q", xs)
    check(seq.itemsize == 8, "word size")
    if sys.byteorder != "little":
        seq.byteswap()
    return seq.tobytes()


def stream(data, handle):
    handle.write(encoded([len(data)]))
    for desc, rows, part in data:
        handle.write(encoded([len(desc), len(rows[0])]))
        handle.write(encoded(x for pair in part for x in pair))
        for row in rows:
            handle.write(encoded(row))


def compile_cpp(out):
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-Wall",
                    "-Wextra", "-Werror", str(HERE / "diagonal.cpp"), "-o", str(out)],
                   check=True)


def positive(data, reverse):
    with TemporaryDirectory() as folder:
        program = Path(folder)/"diagonal"
        compile_cpp(program)
        for flags in ([[], ["--reverse"]] if reverse else [[]]):
            print("Elimination in", "reverse order" if flags else "forward order", flush=True)
            with subprocess.Popen([str(program), *flags], stdin=subprocess.PIPE,
                                  stdout=sys.stderr) as proc:
                stream(data, proc.stdin)
                proc.stdin.close()
                check(proc.wait() == 0, "integer matrix comparison")


def compare(row, fees):
    r = run_path(str(HERE / "reprice.py"))
    d0, d1 = r["DIAGONAL"]
    a, b, c, d, h = row
    p0 = d0 + a + F(b, 4) + F(17*h, 60) - fees[0]
    p1 = d1 + c + F(d, 2) + F(15*h, 68) - fees[1]
    check(p0 < p1, "order of the two prices")
    cut = F(5198388, 10**6)
    q = F(887, 1000)
    v = (q/2 + F(1, 8))/(q*q-F(1, 4))
    y = F(3513, 12500)
    x = F(1, 2)-y
    check(cut > 4*q and v/(cut-4*q+2*v) < y, "mixed share")
    check((cut-1)*x/(8*y) > F(51, 125), "overlap used in the projection")
    check(r["LOWER"] == 23*10**18 and r["B"] == F(23013, 10000), "projection constants")
    out = (x*p0+y*p1-4*r["B"]*r["LOWER"])/(4*(10**28-4*r["LOWER"]))
    check((4+cut)/16 < out < r["EXPECTED"], "threshold and improvement")
    return out


def revised(base, *, reverse=False, expand=False):
    r = run_path(str(HERE / "reprice.py"))
    check(base == r["EXPECTED"], "preceding upper bound")
    data = inputs()
    fees = frame(data)
    if expand:
        direct(data)
    positive(data, reverse)
    first = compare(r["MAIN"], fees)
    other = compare(r["SECOND"], fees)
    check(first == UPPER and other == SECOND, "two bounds")
    print("Refined main upper", first)
    print("Finite-rotation upper", other)
    return first


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--reverse", action="store_true", help="also eliminate in reverse order")
    p.add_argument("--direct", action="store_true", help="also expand the diagonal directly")
    args = p.parse_args()
    r = run_path(str(HERE / "reprice.py"))
    revised(r["EXPECTED"], reverse=args.reverse, expand=args.direct)


if __name__ == "__main__":
    main()
