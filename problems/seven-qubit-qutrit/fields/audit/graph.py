"""Independently check a graph certificate using real ranks and polynomial exterior products."""
import argparse
from fractions import Fraction
import hashlib
import itertools as it
import json
from math import comb, gcd, lcm
from pathlib import Path
import re
import sys

WORDS = tuple(map("".join, it.product("01", repeat=7)))
Z = (0, 0)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    d = dict(pairs)
    check(len(d) == len(pairs), "repeated key")
    return d


def scalar(x):
    u = x if type(x) is list else [x, 0]
    check(len(u) == 2 and all(type(a) is int or (type(a) is str and re.fullmatch(
        r"[+-]?\d+(?:/[1-9]\d*)?", a, re.ASCII)) for a in u), "entry")
    return tuple(Fraction(a) for a in u)


def times(u, v):
    a, b = u
    c, d = v
    return a*c-b*d, a*d+b*c


def total(iters):
    a, b = 0, 0
    for c, d in iters:
        a += c
        b += d
    return a, b


def normalize(v):
    check(any(t != Z for t in v), "zero vector")
    x, y = next(z for z in v if z != Z)
    ratio = (x/(x*x+y*y), -y/(x*x+y*y))
    w = [times(t, ratio) for t in v]
    denom = lcm(*(s.denominator for t in w for s in t))
    return {word: (int(a*denom), int(b*denom)) for word, (a, b) in zip(WORDS, w)}


def vectors(data):
    a = json.loads(data, object_pairs_hook=unique)
    check(type(a) is dict and len(a) == 1, "one input key required")
    g = next(iter(a))
    v = a[g]
    check(type(v) is list and v, "need an array")
    if g == "rows":
        check(len(v) == 128 and all(type(t) is list and t and len(t) == len(v[0]) for t in v),
              "row shape")
        return [normalize(list(map(scalar, col))) for col in zip(*v)]
    check(g == "columns" and all(type(col) is dict and set(col) <= set(WORDS) for col in v), "columns")
    return [normalize([scalar(col.get(w, 0)) for w in WORDS]) for col in v]


def independent(rows):
    """Select original rows by elimination in real and imaginary coordinates."""
    pivots = {}
    keep = []
    for index, row in enumerate(rows):
        prev = len(pivots)
        for h in [0, 1]:
            v = {2*j+k: a for j, (x, y) in enumerate(row)
                 for k, a in enumerate((x, y) if h == 0 else (-y, x)) if a}
            while v:
                p = max(v)
                if p not in pivots:
                    pivots[p] = v
                    break
                w = pivots[p]
                u = {t: a for t in w.keys() | v.keys()
                     if (a := w[p]*v.get(t, 0)-v[p]*w.get(t, 0))}
                if u:
                    m = gcd(*u.values())
                    u = {t: a//m for t, a in u.items()}
                v = u
        check(len(pivots)-prev in (0, 2), "odd rank")
        if prev != len(pivots):
            keep.append(index)
    return keep


def table(v, pair):
    values = {}
    for word, x in v.items():
        label = "".join(word[i] for i in pair)
        suffix = "".join(c for i, c in enumerate(word) if i not in pair)
        values.setdefault(suffix, {})[label] = x
    return [tuple(row[k] for k in ("00", "01", "10", "11")) for _, row in sorted(values.items())]


def det3(rows):
    signed = []
    for a, b, c in it.permutations(range(3)):
        x, y = times(rows[0][a], times(rows[1][b], rows[2][c]))
        signed.append((x, y) if b == (a+1) % 3 else (-x, -y))
    return total(signed)


def invertible(x):
    return times(x[0], x[3]) != times(x[1], x[2])


def has_edge(cols, k):
    if k == 4:
        return False
    if k == 1:
        return True
    basis = []
    for col in cols:
        if len(independent(basis+[col])) > len(basis):
            basis.append(col)
        if len(basis) == k:
            break
    check(len(basis) == k, "pair rank")
    if k == 3:
        # The alternating cofactor signs cancel in the two products of the determinant.
        return invertible([det3([row[:i]+row[i+1:] for row in basis]) for i in range(4)])
    check(k == 2, "unexpected pair rank")
    # A singular plane of two-by-two matrices has a fixed left or right factor.
    # Its annihilator then has this property too. Test the column plane directly.
    return any(invertible(u) for u in basis) or invertible([total(p) for p in zip(*basis)])


def polynomial_zero(arrays):
    """Expand the wedge of the four rows in the parameters of the input."""
    d = len(arrays)
    # A constant basis of the 32 blocks preserves the column space at every parameter.
    slots = independent([[x for mat in arrays for x in mat[i]] for i in range(32)])
    check(len(slots) <= 6, "the other five sites must lie in a transformed symmetric power")
    poly = {((), 0): (1, 0)}
    for row in range(4):
        out = {}
        for (monomial, mask), c in poly.items():
            for i, slot in enumerate(slots):
                if (mask >> i) & 1:
                    continue
                sign = -1 if (mask >> i).bit_count() % 2 else 1
                for j in range(d):
                    v = arrays[j][slot][row]
                    if v == Z:
                        continue
                    key = (tuple(sorted(monomial+(j,))), mask | (1 << i))
                    x, y = times(c, v)
                    a, b = out.get(key, Z)
                    out[key] = a+sign*x, b+sign*y
        poly = {k: v for k, v in out.items() if v != Z}
    return not poly


def read_coefficient(v):
    if type(v) is int:
        return v
    check(type(v) is str and re.fullmatch(r"-?0x[1-9a-f][0-9a-f]*", v), "coefficient")
    n = int(v, 16)
    check(abs(n) >= 2**1024, "hex encoding is reserved for large entries")
    return n


def verify(data, claim):
    ref = json.loads(claim, object_pairs_hook=unique)
    check(type(ref) is dict and ref.get("input_sha256") == hashlib.sha256(data).hexdigest(),
          "input digest")
    vs = vectors(data)
    edges = ref.get("edges")
    check(type(edges) is list, "edges")
    expected = dict(format=1, input_sha256=ref["input_sha256"], columns=len(vs),
                    edges=edges, joint_pair_ranks=[], status="inconclusive", reason="no_common_six")
    n = 0
    nodes = range(7)
    reach = [{j} for j in nodes]
    for pair in it.combinations(nodes, 2):
        cols = [u for v in vs for u in table(v, pair)]
        k = len(independent(list(zip(*cols))))
        expected["joint_pair_ranks"].append(k)
        if not has_edge(cols, k):
            continue
        check(n < len(edges), "a common entangled constraint is missing")
        e = edges[n]
        check(type(e) is list and len(e) == 3 and all(type(j) is int for j in e[:2])
              and tuple(e[:2]) == pair, "edge order")
        q = e[2]
        check(type(q) is list and len(q) == 4 and all(type(t) is list and len(t) == 2
              for t in q), "bra format")
        q = [tuple(map(read_coefficient, t)) for t in q]
        check(invertible(q) and all(total(times(x, y) for x, y in zip(q, t)) == Z
                                    for t in cols), "invalid vanishing bra")
        i, j = pair
        reach[i].add(j)
        reach[j].add(i)
        n += 1
    check(n == len(edges), "extra edges")
    for k in nodes:
        for i in nodes:
            if k in reach[i]:
                reach[i] |= reach[k]
    groups = sorted({tuple(sorted(g)) for g in reach}, key=lambda g: (-len(g), g))
    expected["components"] = list(map(list, groups))
    if len(groups[0]) == 7:
        expected.update(status="excluded", reason="connected")
    if len(groups[0]) == 6:
        pair = sorted([groups[0][0], groups[1][0]])
        keep = independent([list(v.values()) for v in vs])
        d = len(keep)
        check(1 <= d <= 14, "dimension")
        arrays = [table(vs[i], pair) for i in keep]
        expected.update(pair=pair, basis_indices=keep)
        if polynomial_zero(arrays):
            expected.update(status="excluded", reason="six_and_singular", evaluations=comb(d+3, 4))
        else:
            expected["reason"] = "rank_four_found"
            for steps, sample in enumerate(it.combinations_with_replacement(range(d), 4), 1):
                cols = [[total(arrays[j][i][a] for j in sample) for a in range(4)] for i in range(32)]
                if len(independent(list(zip(*cols)))) == 4:
                    expected.update(sample=list(sample), evaluations=steps)
                    break
            else:
                raise ValueError("exterior product disagrees with sample search")
    check(json.dumps(ref, sort_keys=True) == json.dumps(expected, sort_keys=True), "certificate mismatch")
    return expected["status"]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("certificate", help="JSON record, or - for standard input")
    a = ap.parse_args()
    try:
        doc = sys.stdin.buffer.read() if a.certificate == "-" else Path(a.certificate).read_bytes()
        status = verify(a.input.read_bytes(), doc)
        print("Verified", status)
    except (OSError, ValueError) as exc:
        ap.error(str(exc))


if __name__ == "__main__":
    main()
