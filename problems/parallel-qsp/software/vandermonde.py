#!/usr/bin/env python3
"""Construct a quadratic-cost partition by local exchange, with a verifiable stopping test."""
import argparse
import csv
import io
from itertools import combinations
from math import prod
from pathlib import Path

from algebra import isolate
from bench import key, suite
from cases import transform
from exchange_check import verify_exchange
from norms import Domain
from replay import interval
from solve import save
from verify import coefficients, integer, read, require


def proxies(data, k):
    n = data.n
    m = (n+k-1)//k
    mesh = 1 << (1024*max(m, 1)**3-1).bit_length()
    if data.B < 4*mesh:
        raise ArithmeticError("increase root precision for Vandermonde proxies")
    unit = (n+1)*mesh

    def rounded(x):
        return ((x*mesh+data.B//2)//data.B)*(n+1)
    points = [(rounded(x)+i, rounded(y)) for i, (x, y) in enumerate(data.z, 1)]
    points.extend(((128*m+j+1)*unit, 0) for j in range(k*m-n))
    return unit, points


def exchange(data, k):
    integer(k, 1)
    scale, p = proxies(data, k)
    d = [[(x-u)**2+(y-v)**2 for u, v in p] for x, y in p]
    m = len(p)//k
    order = sorted(range(len(p)), key=p.__getitem__)
    cells = [order[a*m:(a+1)*m] for a in range(k)]
    history = []
    while True:
        # Squared product from each point to every other point in each cell.
        prod_to = [[prod(row[j] for j in c if j != i) for c in cells]
                   for i, row in enumerate(d)]
        best, num, den = None, 4, 1
        for a, b in combinations(range(k), 2):
            for i, x in enumerate(cells[a]):
                for j, y in enumerate(cells[b]):
                    h = prod_to[x][b]*prod_to[y][a]
                    l = prod_to[x][a]*prod_to[y][b]*d[x][y]**2
                    if h*den > l*num:
                        best, num, den = (a, i, b, j), h, l
        if best is None:
            break
        a, i, b, j = best
        history.append([cells[a][i], cells[b][j]])
        cells[a][i], cells[b][j] = cells[b][j], cells[a][i]
    bins = [[i for i in c if i < data.n] for c in cells]
    return dict(format="pqsp-exchange-1", points=[list(r) for r in p],
                scale=scale, padded=cells, swaps=len(history), history=history, witness=data.witness(bins))


def standalone(poly, k, bits, accuracy):
    integer(k, 1)
    integer(bits, 16)
    integer(accuracy, 8)
    p = coefficients(poly)
    roots = isolate(p, bits)
    data = Domain(roots, accuracy)
    whole = data.norm(tuple(range(data.n))).report()
    cert = exchange(data, k)
    job = dict(k=k, accuracy=accuracy, whole=whole, best=cert["witness"], gap=1,
               order=list(range(data.n)), cuts=[], actions=[], nodes=0, baselines={})
    record = dict(format="pqsp-1", polynomial=list(map(str, p)), roots=roots, job=job)
    return record, cert


def batch(source, out, write):
    rows = []
    if write:
        out.mkdir(parents=True, exist_ok=True)
    for case in suite():
        k = case[2]
        name = key(case)+".json"
        record = read(source/name)
        cert = exchange(Domain(record["roots"], record["job"]["accuracy"]), k)
        if write:
            save(cert, out/name)
        persisted = read(out/name)
        require(cert == persisted, "stale exchange computation")
        bounds = verify_exchange(record, persisted, transform(*case), k)
        row = dict(case=key(case), swaps=cert["swaps"])
        interval(row, "exchange_K2", bounds)
        rows.append(row)
        print(row["case"], cert["swaps"], row["exchange_K2_hi"], flush=True)
    buf = io.StringIO()
    w = csv.DictWriter(buf, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    path = out/"exchange.csv"
    if write:
        path.write_bytes(buf.getvalue().encode())
    require(path.read_bytes() == buf.getvalue().encode(), "stale exchange table")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path, help="coefficient array, or results directory in batch mode")
    ap.add_argument("output", type=Path, help="fresh directory, or exchange directory in batch mode")
    ap.add_argument("--batch", action="store_true")
    ap.add_argument("--write", action="store_true", help="save recomputed comparison in batch mode")
    ap.add_argument("-k", "--threads", type=int, default=2)
    ap.add_argument("--bits", type=int, default=128)
    ap.add_argument("--accuracy", type=int, default=36)
    args = ap.parse_args()
    if args.batch:
        if args.input.resolve() == args.output.resolve() or (args.output/"costs.csv").exists():
            ap.error("use a separate directory for exchanges")
        batch(args.input, args.output, args.write)
        return
    if args.output.exists():
        ap.error("use a fresh directory")
    p = read(args.input)
    r, c = standalone(p, args.threads, args.bits, args.accuracy)
    bounds = verify_exchange(r, c, p, args.threads)
    args.output.mkdir(parents=True)
    save(r, args.output/"roots.json")
    save(c, args.output/"allocation.json")
    print("swaps", c["swaps"], "squared cost (rounded)", *(float(x) for x in bounds))


if __name__ == "__main__":
    main()
