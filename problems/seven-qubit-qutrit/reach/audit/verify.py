"""Check local changes by direct integer tensor expansion, with no project imports.

Requires a positive normal form for every supplied state. The original file
can be specified to check against a source independent of the report.
"""
import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from math import gcd, lcm
from pathlib import Path
import re
import sys

ZERO = 0, 0
ONE = 1, 0


def require(ok, issue):
    if not ok:
        raise ValueError(issue)


def distinct(kv):
    out = {}
    for k, v in kv:
        require(k not in out, "repeated key")
        out[k] = v
    return out


def scalar(q):
    require(type(q) is int or type(q) is str and re.fullmatch(
        r"-?[0-9]+(?:/[1-9][0-9]*)?", q), "expected exact rational")
    return Fraction(q)


def pair(z):
    if type(z) is list:
        require(len(z) == 2, "complex entry length")
        return tuple(map(scalar, z))
    return scalar(z), Fraction()


def state(d, n):
    if type(d) is list:
        d = {"rows": d}
    require(type(d) is dict, "input object")
    if set(d) == {"rows"}:
        rows = d["rows"]
        require(type(rows) is list and len(rows) == 2**n, "row count")
        require(all(type(r) is list and len(r) == 1 for r in rows), "row width")
        d = {"columns": [{"".join(str(i >> t & 1) for t in range(n)): r[0]
                          for i, r in enumerate(rows)}]}
    require(set(d) == {"columns"} and type(d["columns"]) is list and
            len(d["columns"]) == 1 and type(d["columns"][0]) is dict, "one vector")
    out = {}
    for k, v in d["columns"][0].items():
        require(type(k) is str and len(k) == n and set(k) <= {"0", "1"}, "bad row label")
        z = pair(v)
        if z != ZERO:
            out[k] = z
    require(out, "zero input")
    return out


def clear(values):
    den = lcm(*(a.denominator for q in values for a in q))
    return den, [tuple(int(a*den) for a in q) for q in values]


def times(u, v):
    a, b = u
    x, y = v
    return a*x-b*y, a*y+b*x


def subtract(u, v):
    return u[0]-v[0], u[1]-v[1]


def accumulate(d, key, val):
    a, b = d.get(key, ZERO)
    d[key] = (a+val[0], b+val[1])


def pivots(rows):
    """Sparse Gaussian-integer row operations without complex division."""
    span = {}
    for row in rows:
        w = {k: q for k, q in row.items() if q != ZERO}
        while w:
            k = max(w)
            if k not in span:
                span[k] = w
                break
            r = span[k]
            m = {j: subtract(times(r[k], w.get(j, ZERO)), times(w[k], r.get(j, ZERO)))
                 for j in r.keys() | w.keys()}
            g = gcd(*(a for c, d in m.values() for a in (c, d)))
            w = {j: (a//g, b//g) for j, (a, b) in m.items() if (a, b) != ZERO}
    return list(span.values())


def cofactor(rows, cols):
    i, j, k = cols
    a, b, c = rows
    def minor(p, q):
        return subtract(times(b.get(p, ZERO), c.get(q, ZERO)),
                        times(b.get(q, ZERO), c.get(p, ZERO)))
    x = times(a.get(i, ZERO), minor(j, k))
    y = times(a.get(j, ZERO), minor(k, i))
    z = times(a.get(k, ZERO), minor(i, j))
    return x[0]+y[0]+z[0], x[1]+y[1]+z[1]


def invariants(x):
    # A two-site matrix unit selects one input slice, and writes it
    # to one of four disjoint blocks. Their union spans all errors.
    tests = []
    ranks = []
    entangled = 0
    for i, j in combinations(range(5), 2):
        chunks = [{} for _ in range(4)]
        for word, z in x.items():
            key = int(word[i]+word[j], 2)
            rest = word[:i]+word[i+1:j]+word[j+1:]
            chunks[key][rest] = z
        rows = pivots({a: v[t] for a, v in enumerate(chunks) if t in v}
                      for t in sorted(set().union(*(u.keys() for u in chunks))))
        ranks.append(len(rows))
        if len(rows) == 3:
            # Alternating signs cancel in the two products.
            a, b, c, d = [cofactor(rows, [t for t in range(4) if t != z]) for z in range(4)]
            entangled += times(a, d) != times(b, c)
        for block in chunks:
            for bit, other in product("01", repeat=2):
                tests.append({k[:i]+bit+k[i:j-1]+other+k[j-1:]: z for k, z in block.items()})
    return len(pivots(tests)), ranks, entangled


def represented(n, name, parameter):
    if name != "F1111":
        require(parameter is None, "unexpected parameter")
    if name == "W":
        return {"0"*i+"1"+"0"*(n-i-1): ONE for i in range(n)}
    require(n == 5, "only W is recognized outside five qubits")
    if name == "S":
        return dict.fromkeys(("11000", "00100", "00010", "00001"), ONE)
    if name == "D":
        return dict.fromkeys(("10000", "01000", "00110", "00101", "00011"), ONE)
    if name == "F22":
        return dict.fromkeys(("10000", "01000", "00101", "00011"), ONE)
    if name == "F211":
        return dict.fromkeys(("10000", "01000", "00101", "00010", "00011"), ONE)
    require(name == "F1111", "no supported positive form")
    a, b = pair(parameter)
    require((a, b) not in (ZERO, ONE), "coincident lines")
    # Check the least ordered parameter independently by the six transforms.
    def reciprocal(z):
        x, y = z
        return x/(x*x+y*y), -y/(x*x+y*y)
    values = set()
    z = a, b
    for _ in range(3):
        values.update([z, reciprocal(z)])
        z = reciprocal((1-z[0], -z[1]))
    require((a, b) == min(values), "noncanonical cross ratio")
    y = dict.fromkeys(("10000", "01001", "00100", "00101", "00010"), ONE)
    y["00011"] = a, b
    return y


def verify(r, original=None):
    n = r["qubits"]
    require(type(n) is int and 3 <= n <= 10, "number of qubits")
    require(r["status"] == "classified", "no positive local change to verify")
    entries = state(r["input"], n)
    if original is not None:
        require(state(original, n) == entries, "input differs from supplied state")
    den, nums = clear(entries.values())
    x = dict(zip(entries, nums))
    if n == 5:
        rank, cuts, ent = invariants(x)
        require(type(r["d2"]) is int and type(r["entangled_annihilators"]) is int and
                all(type(j) is int for j in r["pair_ranks"]), "rank data types")
        require((rank, cuts, ent) == (r["d2"], r["pair_ranks"], r["entangled_annihilators"]),
                "matrix-unit check of rank or cut data")
        require(rank == {"W": 26, "F22": 27}.get(r["orbit"], 28), "class and rank differ")
    perm = r["input_site_for_output"]
    require(type(perm) is list and all(type(i) is int for i in perm)
            and sorted(perm) == list(range(n)), "non-permutation")
    require(type(r["local_maps"]) is list and len(r["local_maps"]) == n, "number of maps")
    maps = []
    for M in r["local_maps"]:
        require(type(M) is list and len(M) == 2 and all(
            type(row) is list and len(row) == 2 for row in M), "matrix shape")
        scale, A = clear([pair(t) for row in M for t in row])
        require(times(A[0], A[3]) != times(A[1], A[2]), "singular local map")
        maps.append(A)
        den *= scale
    result = {}
    for word, v in x.items():
        row = {"": v}
        for i, M in zip(perm, maps):
            j = int(word[i])
            row = {k+str(b): times(w, M[j+2*b])
                   for k, w in row.items() for b in (0, 1) if M[j+2*b] != ZERO}
        for k, w in row.items():
            accumulate(result, k, w)
    target = represented(n, r["orbit"], r["parameter"])
    for k in result.keys() | target.keys():
        u, v = target.get(k, ZERO)
        require(result.get(k, ZERO) == (den*u, den*v), "amplitude at "+k)
    return n, r["orbit"], pair(r["parameter"]) if r["parameter"] is not None else None


def read(path):
    text = sys.stdin.read() if path == "-" else Path(path).read_text("utf-8")
    return json.loads(text, object_pairs_hook=distinct)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("report")
    p.add_argument("original", nargs="*")
    args = p.parse_args()
    try:
        require([args.report, *args.original].count("-") <= 1, "stdin used twice")
        r = read(args.report)
        both = "first" in r or "second" in r
        todo = [r["first"], r["second"]] if both else [r]
        require(len(args.original) in (0, len(todo)), "expected one original per state")
        data = [read(path) for path in args.original] or [None]*len(todo)
        out = [verify(a, b) for a, b in zip(todo, data)]
        if both:
            expected = ("different sizes" if out[0][0] != out[1][0] else
                        "equivalent" if out[0] == out[1] else "inequivalent")
            require(r["comparison"] == expected, "comparison result")
            print("Comparison verified. "+expected.capitalize()+".")
        for n, name, _ in out:
            print(f"Verified {name} on {n} qubits. All {2**n} amplitudes match.")
    except (OSError, KeyError, ValueError, ArithmeticError, IndexError, TypeError) as err:
        p.error(str(err))


if __name__ == "__main__":
    main()
