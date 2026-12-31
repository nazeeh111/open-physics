"""Test every complex superposition of three specified seven-qubit states.

Input uses Gaussian rationals. The code, if it exists, may be arbitrary complex.
One portable JSON record is written to standard output. See checks/README.md.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path
import re
import sys


def demand(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique(items):
    d = {}
    for k, v in items:
        demand(k not in d, "duplicate entry")
        d[k] = v
    return d


def scalar(x):
    if type(x) is int or (type(x) is str and re.fullmatch(r"[+-]?[0-9]+(?:/[1-9][0-9]*)?", x)):
        return Fraction(x)
    raise ValueError("use integers or quoted rational numbers with positive denominator")


def gaussian(x):
    if type(x) is list:
        demand(len(x) == 2, "use [real, imaginary]")
        return scalar(x[0]), scalar(x[1])
    return scalar(x), Fraction(0)


def parse(data):
    d = json.loads(data, object_pairs_hook=unique)
    demand(type(d) is dict and set(d) in ({"columns"}, {"rows"}), "expected rows or columns")
    if "rows" in d:
        m = d["rows"]
        demand(type(m) is list and len(m) == 128
               and all(type(r) is list and len(r) == 3 for r in m), "expected 128 by 3")
        cols = [dict(enumerate(col)) for col in zip(*m)]
    else:
        a = d["columns"]
        demand(type(a) is list and len(a) == 3, "expected three columns")
        cols = []
        for col in a:
            demand(type(col) is dict and all(re.fullmatch("[01]{7}", k) for k in col),
                   "use a map of seven-bit labels for each column")
            cols.append({int(k[::-1], 2): v for k, v in col.items()})
    out = []
    for col in cols:
        z = {k: gaussian(v) for k, v in col.items()}
        g = lcm(*(x.denominator for t in z.values() for x in t))
        v = {k: (int(g*a), int(g*b)) for k, (a, b) in z.items() if a or b}
        demand(v, "zero column")
        # A phase common to every component of a column is irrelevant.
        # Dividing by one entry here also avoids realifying a real ray.
        c, d = v[min(v)]
        z = {k: (a*c+b*d, b*c-a*d) for k, (a, b) in v.items()}
        h = gcd(*(w for pair in z.values() for w in pair))
        out.append({k: (a//h, b//h) for k, (a, b) in z.items()})
    return out


def rank(vectors):
    """Integer column reduction of the realification of a Gaussian matrix."""
    pivots = {}
    real = all(not b for v in vectors for a, b in v.values())
    for v in vectors:
        for j in range(1 if real else 2):
            row = {2*i+k: x for i, (a, b) in v.items()
                   for k, x in enumerate((-b, a) if j else (a, b)) if x}
            while row:
                p = min(row)
                g = gcd(*row.values())
                if g > 1:
                    row = {i: x//g for i, x in row.items()}
                if p not in pivots:
                    pivots[p] = row
                    break
                old = pivots[p]
                a, b = old[p], row[p]
                g = gcd(a, b)
                a, b = a//g, b//g
                row = {i: x for i in old.keys() | row.keys()
                       if (x := a*row.get(i, 0)-b*old.get(i, 0))}
    demand(real or len(pivots) % 2 == 0, "realification rank")
    return len(pivots) if real else len(pivots)//2


def errors(v):
    for x in range(128):
        if x.bit_count() > 2:
            continue
        for z in range(128):
            if (x | z).bit_count() in (0, 2):
                yield {k ^ x: (-a, -b) if (z & k).bit_count() % 2 else (a, b)
                       for k, (a, b) in v.items()}


def alternating(v, w):
    a = b = 0
    for i, (x, y) in v.items():
        s, t = w.get(i ^ 127, (0, 0))
        sign = (-1)**i.bit_count()
        a += sign*(x*s-y*t)
        b += sign*(y*s+x*t)
    return a, b


def cut(v):
    for count in (2, 3):
        for sites in combinations(range(7), count):
            mask = sum(1 << i for i in sites)
            cols = {}
            for k, val in v.items():
                cols.setdefault(k & mask, {})[k & ~mask] = val
            if rank(list(cols.values())) == 1:
                return list(sites)
    return None


def certificate(data):
    vectors = parse(data)
    demand(rank(vectors) == 3, "columns must be linearly independent")
    cols = [list(errors(v)) for v in vectors]
    single = [rank(t) for t in cols]
    paired = [{k: alternating(vectors[i], v) for k, v in enumerate(cols[j])}
              for i, j in combinations(range(3), 2)]
    spin = rank(paired)
    joint = rank([{128*i+k: z for i, u in enumerate(piece) for k, z in u.items()}
                  for piece in zip(*cols)])
    cuts = [cut(v) for v in vectors]
    passed = (spin == 3 and joint == sum(single)-3)
    status = "undecided"
    if passed:
        only = [i for i in range(3) if single[i] <= 121 and cuts[i] is None]
        status = "coordinate_subspace" if only else "excluded"
    return {"input_sha256": sha256(data).hexdigest(), "status": status,
            "individual_ranks": single, "joint_rank": joint, "spin_rank": spin,
            "product_cuts": cuts, "relation_dimension": sum(single)-joint}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("file", help="input JSON, or - for standard input")
    args = ap.parse_args()
    try:
        data = sys.stdin.buffer.read() if args.file == "-" else Path(args.file).read_bytes()
        print(json.dumps(certificate(data), indent=2))
    except (OSError, ValueError) as e:
        ap.error(str(e))


if __name__ == "__main__":
    main()
