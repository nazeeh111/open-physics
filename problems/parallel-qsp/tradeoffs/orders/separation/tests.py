"""Verify every saved certificate, exercise failures and optionally rebuild."""
import argparse
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

from verify import _branch, decode, encode, prove, read_case, require, verify

HERE = Path(__file__).resolve().parent


def rejects(why, action):
    try:
        action()
    except ValueError as exc:
        require(why in str(exc), f"expected {why}, got {exc}")
    else:
        raise RuntimeError(f"missed corruption: {why}")


def controls():
    case = (HERE/"cases/unequal.json").read_bytes()
    good = decode((HERE/"certificates/unequal.json").read_bytes())

    def substitute(**changes):
        verify(case, encode({**good, **changes}).encode("ascii"))

    rejects("different input", lambda: substitute(input_sha256="0"*64))
    rejects("proof summary", lambda: substitute(proof={**good["proof"], "cells": 0}))
    rejects("bad label", lambda: substitute(labels=[False]+good["labels"][1:]))
    rejects("wrong group counts", lambda: substitute(labels=[1]+good["labels"][1:]))
    rejects("duplicate JSON key", lambda: read_case(b'{"sizes":[],"sizes":[]}'))
    rejects("numbers must be integers", lambda: read_case(b'{"points":[[0.0,0]],"sizes":[1]}'))
    rejects("negative squared height", lambda: read_case(b'{"points":[[0,-1]],"sizes":[1]}'))
    # A true collision inside the sparse disk centered at 1/128 of radius 1/128.
    line = [(Q(i,64), Q(0)) for i in range(32)]
    wrong = [0, 0]+list(range(1,16))*2
    rejects("insufficient witnesses", lambda: prove(line, [2]*16, wrong))
    # Counts are exact but a dyadic cell containing only zero has error 41.
    split = [(Q(a), Q(0)) for a in (0, 1) for _ in range(82)]
    rejects("moment bound", lambda: prove(split, [82]*2, [0]*82+[1]*82))
    # An exact equality in a degenerate branch, then just beyond the boundary.
    require(_branch((1,5), (1,5), (4,20)), "missed tangency")
    require(not _branch((1,5), (1,5), (4,21)), "accepted false tangency")
    print("Rejected 9 invalid inputs or certificates. Tangency controls passed.", file=sys.stderr)


def construction_checks():
    from solve import _marked, _word, solve

    class Tracked(Q):
        __hash__ = Q.__hash__
        equalities = 0

        def __eq__(self, other):
            Tracked.equalities += 1
            return super().__eq__(other)

    # Distinct coordinates with one hash value must not trigger pairwise scans.
    data = [(Tracked((101+i)*sys.hash_info.modulus), Q(0)) for i in range(512)]
    require(len({hash(t) for t, _ in data}) == 1, "expected colliding hashes")
    require(not _marked(data, 7), "outside chart")
    require(Tracked.equalities <= 8*len(data), "projection sweep has excess equality tests")
    tried = 0
    for g in range(1,7):
        for sizes in product(range(1,5), repeat=g):
            if max(sizes) > 2*min(sizes):
                continue
            n = sum(sizes)
            counts, prev = [0]*g, [-g]*g
            for j, k in enumerate(_word(sizes)):
                require(j-prev[k] >= g//2, "schedule spacing")
                counts[k] += 1
                prev[k] = j
                require(all(abs(c*n-(j+1)*s) <= 4*n for c, s in zip(counts, sizes)),
                        "schedule prefix")
            require(tuple(counts) == sizes, "schedule totals")
            tried += 1
    # Ties, chart boundary, an irrational height and close locations.
    sites = [[-100,0],[100,0],[100,1],[0,10000],[0,10001],[0,0],[0,0],
             ["1/4","1/4"], [1,"1/4"],["1/4", "1/3"],
             [str(Q(1,4)+Q(1,2**70)), "1/4"], ["1/4",str(Q(1,4)+Q(1,2**96))]]
    for g in (1,2,3,4,5,9,12,23):
        sizes = [4 if j%2 else 8 for j in range(g)]
        raw = encode({"sizes": sizes, "points": [sites[i%len(sites)] for i in range(sum(sizes))]})
        case = raw.encode("ascii")
        points, _, _ = read_case(case)
        direct = [i for i,(x,h) in enumerate(points) if x*x+h <= 10000 and
                  2*sum(t <= h and 4*(x-y)**2 <= 9*h for y,t in points) < g]
        require(_marked(points,g) == sorted(direct,key=lambda i:points[i][0]), "rectangle count")
        verify(case, solve(case))
    print(f"Passed {tried} schedule checks, 8 boundary cases and hash collision control.",
          file=sys.stderr)


def run(rebuild):
    if rebuild:
        from solve import solve
    cases = {p.name for p in (HERE/"cases").glob("*.json")}
    proofs = {p.name for p in (HERE/"certificates").glob("*.json")}
    require(cases and cases == proofs, "input and certificate sets differ")
    print("case,n,groups,pairs,witnesses,cells,moment_upper")
    for name in sorted(cases):
        case = (HERE/"cases"/name).read_bytes()
        cert = (HERE/"certificates"/name).read_bytes()
        report = verify(case, cert)
        if rebuild:
            require(solve(case) == cert, f"regeneration differs for {name}")
        pts, sizes, _ = read_case(case)
        whole, frac = divmod(report["moment_upper_millionths"], 10**6)
        print(name[:-5], len(pts), len(sizes), report["pairs"], report["witnesses"],
              report["cells"], f"{whole}.{frac:06d}", sep=",", flush=True)
    controls()
    if rebuild:
        construction_checks()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="regenerate and test the solver")
    run(parser.parse_args().rebuild)
