"""Check a complex span against the pair-constraint theorem. Only the Python standard library is used."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from math import comb, gcd, lcm
from pathlib import Path
import re
import runpy
import sys

SITES = range(7)
PAIRS = list(combinations(SITES, 2))
ZERO = (0, 0)
ONE = (1, 0)


def require(test, message):
    if not test:
        raise ValueError(message)


def unique(items):
    a = dict(items)
    require(len(a) == len(items), "duplicate JSON key")
    return a


def rational(s):
    if type(s) is int or (type(s) is str and re.fullmatch(r"[+-]?[0-9]+(/[1-9][0-9]*)?", s)):
        return Fraction(s)
    raise ValueError("use integers, quoted fractions, or [real, imaginary]")


def number(x):
    value = x if type(x) is list else [x, 0]
    require(len(value) == 2, "complex entries have two parts")
    return tuple(map(rational, value))


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def primitive(row):
    """Clear a common Gaussian scalar exactly. Orient the first nonzero entry on the positive real axis."""
    a, b = next((x for x in row if x != ZERO), ZERO)
    if a == b == 0:
        return row
    if b == 0:
        v = row
    else:
        v = [mul(x, (a, -b)) for x in row]
    u = gcd(*(t for x in v for t in x))
    if b == 0 and a < 0:
        u = -u
    return [(s//u, t//u) for s, t in v]


def read(data):
    obj = json.loads(data, object_pairs_hook=unique)
    require(type(obj) is dict and set(obj) in ({"columns"}, {"rows"}), "expected columns or rows")
    if "columns" in obj:
        raw = obj["columns"]
        require(type(raw) is list and raw, "supply at least one column")
        cols = []
        for v in raw:
            require(type(v) is dict and all(re.fullmatch("[01]{7}", k) for k in v),
                    "use seven-bit labels")
            row = [0]*128
            for w, x in v.items():
                row[int(w, 2)] = x
            cols.append(row)
    else:
        rows = obj["rows"]
        require(type(rows) is list and len(rows) == 128 and all(type(x) is list for x in rows)
                and len({len(x) for x in rows}) == 1 and rows[0], "expected 128 equally long nonempty rows")
        cols = zip(*rows)
    answer = []
    for col in cols:
        v = [number(x) for x in col]
        d = lcm(*(a.denominator for x in v for a in x))
        row = primitive([(int(a*d), int(b*d)) for a, b in v])
        require(any(x != ZERO for x in row), "zero column")
        answer.append(row)
    return answer


def eliminate(rows, width):
    """Return an echelon basis and the indices of the original generators retained."""
    base = {}
    keep = []
    for index, row in enumerate(rows):
        while True:
            j = next((i for i, x in enumerate(row) if x != ZERO), None)
            if j is None:
                break
            if j not in base:
                base[j] = primitive(row)
                keep.append(index)
                break
            ref = base[j]
            a, b = ref[j], row[j]
            row = primitive([sub(mul(a, x), mul(b, y)) for x, y in zip(row, ref)])
        if len(base) == width:
            break
    return base, keep


def dual_rows(base):
    for j in range(4):
        if j in base:
            continue
        v = [ZERO]*4
        v[j] = ONE
        for i in sorted(base, reverse=True):
            row = base[i]
            s = ZERO
            for h in range(i+1, 4):
                s = sub(s, mul(row[h], v[h]))
            v = [mul(row[i], q) for q in v]
            v[i] = s
            v = primitive(v)
        yield v


def entangled(base):
    # A quadratic vanishing on each basis row and on every pairwise sum is identically zero.
    rows = list(dual_rows(base))
    for v in rows:
        if mul(v[0], v[3]) != mul(v[1], v[2]):
            return v
    for a, b in combinations(rows, 2):
        rowsum = [(s+u, t+v) for (s, t), (u, v) in zip(a, b)]
        if mul(rowsum[0], rowsum[3]) != mul(rowsum[1], rowsum[2]):
            return primitive(rowsum)
    return None


def slices(col, i, j):
    a, b = 1 << (6-i), 1 << (6-j)
    for t in range(128):
        if not (t & (a | b)):
            yield [col[t], col[t | b], col[t | a], col[t | a | b]]


def connected(edges):
    groups = [{k} for k in SITES]
    for i, j, _ in edges:
        p, q = (next(t for t in groups if k in t) for k in (i, j))
        if p != q:
            p.update(q)
            groups.remove(q)
    return sorted((sorted(s) for s in groups), key=lambda s: (-len(s), s))


def grid(cols, pair):
    tables = [list(slices(v, *pair)) for v in cols]
    count = 0
    for indices in combinations_with_replacement(range(len(cols)), 4):
        count += 1

        def rows():
            for blocks in zip(*(tables[k] for k in indices)):
                yield [(sum(t[0] for t in z), sum(t[1] for t in z)) for z in zip(*blocks)]

        if len(eliminate(rows(), 4)[0]) == 4:
            return count, list(indices)
    require(count == comb(len(cols)+3, 4), "grid size")
    return count, None


def component(n):
    # Products and minors may outgrow the interpreter's decimal conversion limit.
    return n if n.bit_length() <= 1024 else hex(n)


def certificate(data):
    raw = read(data)
    all_edges = []
    ranks = []
    for i, j in PAIRS:
        base, _ = eliminate((row for v in raw for row in slices(v, i, j)), 4)
        ranks.append(len(base))
        row = entangled(base)
        if row is not None:
            all_edges.append([i, j, [[component(n) for n in z] for z in row]])
    groups = connected(all_edges)
    largest = groups[0]
    result = {"format": 1, "input_sha256": sha256(data).hexdigest(), "columns": len(raw),
              "joint_pair_ranks": ranks, "edges": all_edges, "components": groups,
              "status": "inconclusive", "reason": "no_common_six"}
    if len(largest) == 7:
        result.update(status="excluded", reason="connected")
    elif len(largest) == 6:
        pair = sorted([largest[0], groups[1][0]])
        _, keep = eliminate(raw, 128)
        require(len(keep) <= 14, "a common six-site tree allows at most 14 dimensions")
        n, witness = grid([raw[k] for k in keep], pair)
        result.update(pair=pair, basis_indices=keep, evaluations=n)
        if witness is None:
            result.update(status="excluded", reason="six_and_singular")
        else:
            result.update(reason="rank_four_found", sample=witness)
    return result


def explain(x):
    if x["status"] == "excluded":
        print("Every nonzero complex combination is excluded from the pair kernel.")
    else:
        print("Inconclusive. The test does not establish membership in the pair kernel.")
    print("Sites 0 through 6 form the common components", x["components"])
    if "pair" in x:
        print("Tested pair", x["pair"], "on", x["evaluations"], "four-term sums.")
    if x["reason"] == "rank_four_found":
        print("A combination has rank four on this cut. Other combinations may still be excluded.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("file", help="input JSON, or - for standard input")
    ap.add_argument("--verify", action="store_true", help="run the independent verifier before reporting")
    ap.add_argument("--explain", action="store_true", help="print a short explanation in place of JSON")
    args = ap.parse_args()
    try:
        data = sys.stdin.buffer.read() if args.file == "-" else Path(args.file).read_bytes()
        result = certificate(data)
        encoded = json.dumps(result, indent=2)
        if args.verify:
            verify = runpy.run_path(str(Path(__file__).resolve().parent.parent / "audit" / "graph.py"))
            verify["verify"](data, encoded.encode())
            print("Independent verification passed.", file=sys.stderr)
        if args.explain:
            explain(result)
        else:
            print(encoded)
    except (OSError, ValueError) as exc:
        ap.error(str(exc))


if __name__ == "__main__":
    main()
