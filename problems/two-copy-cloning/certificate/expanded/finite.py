#!/usr/bin/env python3
"""Alternative projection calculation with physical products and finite rotations.

Use after direct.py and debits.py. This script assumes the base ledger
and positive definiteness of the six debited forms. It rebuilds the signed
diagonal, shifted squares and equation terms. It computes the two matrix
products one column at a time with arbitrary precision integers.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
from runpy import run_path
import gzip
import json

HERE = Path(__file__).resolve().parent
L = run_path(str(HERE / "ledger.py"))
P = run_path(str(HERE / "debits.py"))
A = run_path(str(HERE / "direct.py"))
V = A["OLD"]
SHIFT = "40e4472afde122445b8d4782b0bb468c1bd70358314196adf9a5b8f42e0666f7"


def physical(x, y, items):
    """Multiply referee Paulis and the two players' factors separately."""
    def phase(i, j):
        return V['e1'](i//4, j//4) + V['e1'](i%4, j%4)

    ref = h = 0
    words = ([], [])
    for side, k in items:
        p = k % 16
        h -= phase(ref, p)
        ref ^= p
        w = words[side]
        if w and w[-1]//16 == k//16:
            q = w.pop() % 16
            h += phase(q, p)
            if q != p:
                w.append(k-p+(p^q))
        else:
            w.append(k)
    for w in reversed(words):
        if w and w[0]//16 == x:
            p = w.pop(0) % 16
            h -= phase(p, ref)
            ref ^= p
    for w in words:
        if w and w[-1]//16 == y:
            p = w.pop() % 16
            h -= phase(ref, p)
            ref ^= p
    if x == y and any(not words[(x >> (1-j)) & 1] and ref & r
                      for j, r in enumerate([12, 3])):
        return None, 0
    tag, p = V['key'](x, y, tuple(words[0]), tuple(words[1]))
    if p is None:
        return None, 0
    assert (h-p) % 2 == 0
    return tag, 1-(h-p) % 4


def add(dest, x, y, items, value):
    tag, sign = physical(x, y, items)
    if sign:
        dest[tag] += sign*value


def pair(row):
    _, a, b = row
    return [(0, k) for k in a] + [(1, k) for k in b]


def axes(row):
    # A simultaneous permutation does not affect the classified real product.
    a = [0]
    b = [0]
    for k in row[1]+row[2]:
        i, j = divmod(k % 16, 4)
        if i not in a:
            a.append(i)
        if j not in b:
            b.append(j)
    a.extend(t for t in range(1, 4) if t not in a)
    b.extend(t for t in range(1, 4) if t not in b)
    return [(k & 48) + 4*a.index(k//4 % 4) + b.index(k % 4) for k in range(64)]


def rename(row, move):
    x, a, b = row
    return x, tuple(move[t] for t in a), tuple(move[t] for t in b)


def column_weights(f, data, t, c, keep):
    n = len(f)
    m = len(c)
    assert n == len(t) == len(data) and len(keep) == m
    assert all(len(a) == m and all(type(i) is int for i in a) for a in c+t)
    out = [[0]*m for _ in range(n)]
    for j, v in enumerate(zip(*t, strict=True)):
        h = [0]*n
        for x, a in zip(v, f, strict=True):
            if x:
                for k, u in enumerate(a):
                    h[k] += x*u
        # h is F^T v. No packing of columns.
        b = [sum(u*y for u, y in zip(row, h, strict=True))-z*k*x
             for row, (z, k), x in zip(f, data, v, strict=True)]
        for i, x in enumerate(b):
            out[i][j] = 8*10**15*x
        for i, r in enumerate(keep):
            out[r][j] -= 4*sum(row[i]*value for row, value in zip(t, b, strict=True))
            out[r][j] -= 10**30*sum(a*z for a, z in zip(c[i], c[j], strict=True))
    return out


def square(out, block, vectors, grouped=True):
    desc, f, d = block
    t, c = vectors
    keep = [i for i, ((_, a, b), _, _) in enumerate(desc) if len(a)+len(b) < 2]
    w = column_weights(f, d, t, c, keep)
    # Explicitly form both axis sums before classifying any products.
    _, lhs = A['lift'](desc)
    _, rhs = A['lift']([desc[i] for i in keep])
    print("Direct shift", len(w), len(keep), len(lhs), len(rhs), flush=True)
    groups = {}
    for u, cu in lhs.items():
        v = [0]*len(keep)
        for i, k in cu.items():
            if k:
                for j, x in enumerate(w[i]):
                    v[j] += k*x
        move = axes(u) if grouped else list(range(64))
        left = rename(u, move)
        target = groups.setdefault(left, Counter())
        for r, cr in rhs.items():
            z = sum(k*v[i] for i, k in cr.items())
            if z:
                target[rename(r, move)] += z
    for left, right in groups.items():
        start = pair(left)[::-1]
        for r, z in right.items():
            if z:
                add(out, left[0], r[0], start+pair(r), -z)


def eigen(out, data):
    for x, y, ops, coeff in V["others"]({"equations": data["zeros"]}):
        add(out, x, y, ops, coeff*10**40)
    q = F(data["at"], 10**12)
    u, v = data["masses"]
    assert type(u) is type(v) is int
    for x, y, k in [(0, 3, u), (1, 2, v)]:
        out[x, x, (), ()] += k*10**40*(q-1)
        out[x, y, (), ()] -= k*10**40
        out[0, 1, (), ()] -= 2*k*10**40
    limit = abs(u)+abs(v)
    for (x, y, a, b), reverse, w in data["eigen"]:
        assert type(w) is int and reverse in (0, 1)
        h = w*10**40
        limit += 16*abs(w)
        p = x if reverse else y
        word = pair((x, a, b))
        # Insert on the left in the reverse case. No adjoint sign rule is needed.
        for j, k in product(range(4), range(16)):
            r = k & (15, 12, 3, 0)[p]
            s = k ^ r
            test = ([(0, 16*p+r)] if r else []) + ([(1, 16*p+s)] if s else [])
            if reverse:
                add(out, j, y, test+word, h)
            else:
                add(out, x, j, word+test, h)
        add(out, x, y, word, -16*h*q)
    return limit


def reduce_finite(tags, raw, python):
    pos = {v: j for j, v in enumerate(tags)}
    assert len(pos) == len(tags)
    relations = {}
    for _, vec in V['finite_rows'](tags, pos, python):
        while vec:
            h = max(vec)
            k = vec.pop(h)
            if h not in relations:
                relations[h] = {i: -v//k if type(k) is type(v) is int and v % k == 0
                                 else -F(v, k) for i, v in vec.items()}
                break
            for i, z in relations[h].items():
                vec[i] = vec.get(i, 0)+k*z
                if vec[i] == 0:
                    del vec[i]
    assert len(relations) == 321757
    print("Finite pivots", len(relations), flush=True)
    values = [raw[k] for k in tags]
    for k in sorted(relations, reverse=True):
        c = values[k]
        for i, v in relations[k].items():
            values[i] += c*v
        values[k] = 0
    return Counter({k: v for k, v in zip(tags, values, strict=True) if v})


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--python-rotations", action="store_true")
    p.add_argument("--ungrouped", action="store_true",
                   help="skip the common permutation optimization for the shifted terms")
    args = p.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O")
    doc = L["read_source"]()
    tags = list(map(V["unpack"], doc["labels"]))
    table = L["validate"](L["supplied"]())
    out = Counter({k: 10**30*y for k, y in zip(tags, table, strict=True)})
    raw = (HERE / "projection.json.gz").read_bytes()
    assert sha256(raw).hexdigest() == SHIFT
    data = json.loads(gzip.decompress(raw))
    assert data["denominator"] == 10**15 and data["units"] == 10**20
    blocks = P["data"](doc)
    for i, z in enumerate(P["by_frame"](blocks)):
        out[i, i, (), ()] -= 10**30*z
    slope = eigen(out, data)
    for b, v in zip(blocks[:3], data["blocks"], strict=True):
        square(out, b, v, not args.ungrouped)
    known = set(tags)
    assert not [k for k, v in out.items() if v and k not in known]
    assert all(int(x) == x for x in out.values())
    out = reduce_finite(tags, {k: int(out[k]) for k in tags}, args.python_rotations)
    a, b = (out.pop((x, x, (), ())) for x in (0, 1))
    # Check the two endpoints of the permitted mass interval separately.
    rest = sum(abs(v) for v in out.values())
    q = F(data["at"], 10**12)
    print("Finite diagonal", a, b, flush=True)
    print("Finite residual", rest, "slope multiplier", slope, flush=True)
    assert F(5197, 1000) <= 4*(q-1) and q < F(23013, 10000)
    costs = []
    for mass in (7, 8):
        weights = {(0, 0): 4*mass, (0, 3): mass, (0, 1): 16,
                   (1, 1): 4*(16-mass), (1, 2): 2*(16-mass)}
        r = sum(weights[k[:2]]*abs(v) for k, v in out.items())
        costs.append(F(4*(a*mass+b*(16-mass))+r, 128*10**60))
    parts = Counter()
    for key, value in out.items():
        parts[key[:2]] += abs(value)
    print("Finite classes", sorted(parts.items()), flush=True)
    print("Comparison", max(costs), flush=True)
    assert max(costs) < q
    assert 128*10**30*L["COST"]+9*10**40*slope < 32*10**60
    print("Independent strict upper bound", q/4, flush=True)


if __name__ == "__main__":
    main()
