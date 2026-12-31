"""Read an input and a claimed plane certificate. Recompute with matrix units."""
from fractions import Fraction
from itertools import product, combinations
from math import gcd, lcm
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys

BASIS = ["".join(bits[::-1]) for bits in product("01", repeat=7)]
ZERO = (0, 0)


def check(t, detail):
    if not t:
        raise ValueError(detail)


def obj(items):
    x = dict(items)
    check(len(x) == len(items), "duplicate key")
    return x


def parse(data):
    a = json.loads(data, object_pairs_hook=obj)
    check(type(a) is dict, "input")
    if list(a) == ["columns"]:
        m = a["columns"]
        check(type(m) is list and len(m) == 3
              and all(type(row) is dict and set(row) <= set(BASIS) for row in m), "labels")
    else:
        check(list(a) == ["rows"], "structure")
        mat = a["rows"]
        check(type(mat) is list and len(mat) == 128
              and all(type(row) is list and len(row) == 3 for row in mat), "shape")
        m = [dict(zip(BASIS, col)) for col in zip(*mat)]
    frames = []
    for col in m:
        vec = {}
        for word, v in col.items():
            parts = v if type(v) is list else [v, 0]
            check(len(parts) == 2 and all(type(z) in (int, str) and
                  re.fullmatch(r"[+-]?\d+(/[1-9]\d*)?", str(z), re.ASCII) for z in parts), "number")
            pair = tuple(map(Fraction, parts))
            if any(pair):
                vec[word] = pair
        g = lcm(*(r.denominator for pair in vec.values() for r in pair))
        frames.append({s: (int(g*x), int(g*y)) for s, (x, y) in vec.items()})
    return frames


def multiply(u, v):
    a, b = u
    c, d = v
    return a*c-b*d, b*c+a*d


def sub(u, v):
    return u[0]-v[0], u[1]-v[1]


def primitive(row):
    """A unique integral representative of a Gaussian projective row.

    Cancel its phase first. A common factor such as 2+i otherwise survives
    division by the ordinary integer gcd and can compound at every pivot.
    Multiplication by the conjugate of the pivot turns a common Gaussian
    factor into its integer norm. Make the resulting real pivot positive.
    """
    if not row:
        return {}
    a, b = row[max(row)]
    if b:
        row = {k: multiply(t, (a, -b)) for k, t in row.items()}
    elif a < 0:
        row = {k: (-x, -y) for k, (x, y) in row.items()}
    d = gcd(*(c for pair in row.values() for c in pair))
    return {k: (x//d, y//d) for k, (x, y) in row.items()}


def dim(rows):
    """Direct Gaussian-integer elimination using last nonzero positions."""
    piv = {}
    for v in sorted(rows, key=len):
        r = primitive({s: z for s, z in v.items() if any(z)})
        while r:
            j = max(r)
            if j not in piv:
                piv[j] = r
                break
            g = piv[j]
            s = {h: z for h in r.keys() | g.keys()
                 if any(z := sub(multiply(g[j], r.get(h, ZERO)), multiply(r[j], g.get(h, ZERO))))}
            r = primitive(s)
    return len(piv)


def tables(state):
    table = {word: {} for word in BASIS}
    for word, x in state.items():
        table[word][0] = x
        for k, (i, j) in enumerate(combinations(range(7), 2)):
            # For each input bit the only nonzero actions are the diagonal
            # sign and one of the two matrix units changing that bit.
            letters = [("0", "1", 1) if word[t] == "0" else ("1", "0", -1) for t in (i, j)]
            for u, v in product((0, 1), repeat=2):
                target = list(word)
                target[i], target[j] = letters[0][u], letters[1][v]
                left = 0 if not u else 1+int(word[i])
                right = 0 if not v else 1+int(word[j])
                sign = (1 if u else letters[0][2])*(1 if v else letters[1][2])
                table["".join(target)][1+9*k+3*left+right] = (sign*x[0], sign*x[1])
    return table


def dual(state, table):
    z = {}
    for word, value in state.items():
        rev = "".join({"0": "1", "1": "0"}[b] for b in word)
        for k, pair in table[rev].items():
            a, b = multiply(value, pair)
            c, d = z.get(k, ZERO)
            sign = 1 if word.count("1") % 2 == 0 else -1
            z[k] = c+sign*a, d+sign*b
    return z


def product_cut(state):
    pivot = next(iter(state))
    for sites in (*combinations(range(7), 2), *combinations(range(7), 3)):
        for word in BASIS:
            a = "".join(word[i] if i in sites else pivot[i] for i in range(7))
            b = "".join(pivot[i] if i in sites else word[i] for i in range(7))
            if multiply(state[pivot], state.get(word, ZERO)) != multiply(
                    state.get(a, ZERO), state.get(b, ZERO)):
                break
        else:
            return list(sites)
    return None


def verify(data, report):
    receipt = json.loads(report, object_pairs_hook=obj)
    check(type(receipt) is dict, "certificate")
    states = parse(data)
    check(dim(states) == 3, "linear independence")
    maps = [tables(state) for state in states]
    sizes = [dim(list(t.values())) for t in maps]
    r = dim([v for table in maps for v in table.values()])
    s = dim([dual(states[i], maps[j]) for i, j in [(1, 0), (2, 1), (0, 2)]])
    cuts = [product_cut(x) for x in states]
    outcome = "excluded"
    if any(cut is None and size < 122 for cut, size in zip(cuts, sizes)):
        outcome = "coordinate_subspace"
    if r+3 != sum(sizes) or s != 3:
        outcome = "undecided"
    table = dict(individual_ranks=sizes, joint_rank=r, spin_rank=s, product_cuts=cuts,
                 input_sha256=hashlib.sha256(data).hexdigest(), status=outcome,
                 relation_dimension=sum(sizes)-r)
    check(json.dumps(table, sort_keys=True) == json.dumps(receipt, sort_keys=True),
          "certificate mismatch")
    return outcome


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", type=Path)
    p.add_argument("certificate", help="report JSON or - for standard input")
    args = p.parse_args()
    try:
        data = args.file.read_bytes()
        report = sys.stdin.buffer.read() if args.certificate == "-" else Path(args.certificate).read_bytes()
        print("Verified result", verify(data, report))
    except (ValueError, OSError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
