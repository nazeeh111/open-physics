"""Verify a positive family.py result by erasing subsets, without Pauli matrices.

The first argument is the result JSON. The optional second argument is the
input family. Use '-' for standard input for either argument. No project
imports, floating-point tolerances or files written.
"""
import argparse
import json
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt, lcm, comb
from pathlib import Path
import sys


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def unique(pairs):
    out = dict(pairs)
    require(len(out) == len(pairs), "repeated key")
    return out


def read(name):
    t = sys.stdin.read() if name == "-" else Path(name).read_text("utf-8")
    return json.loads(t, object_pairs_hook=unique)


def ratio(x):
    require(type(x) in (int, str), "expected exact number")
    return Fraction(x)


def scalar(a):
    if isinstance(a, list):
        require(len(a) == 2, "two components required")
        return ratio(a[0]), ratio(a[1])
    return ratio(a), Fraction(0)


def column(n, terms):
    # Clear rational denominators by a common scale. Norms below are
    # calculated on the original column using the returned denominator.
    rows = defaultdict(list)
    den = 1
    for r, v in terms:
        require(isinstance(v, dict) and r >= 0, "invalid term")
        for x, a in v.items():
            require(len(x) == n and not set(x)-set("01"), "bad bit name")
            u, w = scalar(a)
            if r and (u or w):
                rows[x].append((r, u, w))
                den = lcm(den, u.denominator, w.denominator)
    col = {x: [(r, int(den*a), int(den*b)) for r, a, b in items] for x, items in rows.items()}
    return col, den


@lru_cache(maxsize=128)
def rational_root(x):
    i, j = isqrt(x.numerator), isqrt(x.denominator)
    return Fraction(i, j) if i*i == x.numerator and j*j == x.denominator else None


def zero(terms):
    # Products of distinct square classes form a Q-basis of a multiquadratic
    # field. Equal classes have rational square-root ratios. No factoring.
    reps = {}
    for r, (a, b) in terms.items():
        if not (a or b):
            continue
        for s, (x, y) in reps.items():
            factor = rational_root(r/s)
            if factor is not None:
                reps[s] = x+factor*a, y+factor*b
                break
        else:
            reps[r] = (a, b)
    return not any(a or b for a, b in reps.values())


def add(v, r, a, b):
    u, w = v.get(r, (0, 0))
    v[r] = (u+a, w+b)


def subtract_product(out, v, w, sign):
    for r, (a, b) in v.items():
        for t, (c, d) in w.items():
            add(out, r*t, sign*(a*c-b*d), sign*(a*d+b*c))


def marginal(v, w, kept):
    """Entries of tr_complement |v><w|, labeled by the erased outputs."""
    def split(col):
        by_rest = defaultdict(list)
        for x, a in col.items():
            bit = "".join(x[i] for i in kept)
            rest = "".join(c for i, c in enumerate(x) if i not in kept)
            by_rest[rest].append((bit, a))
        return by_rest

    p, q = split(v), split(w)
    result = defaultdict(dict)
    for u in p.keys() & q.keys():
        for i, xs in p[u]:
            for j, ys in q[u]:
                block = result[i, j]
                for r, a, b in xs:
                    for s, c, d in ys:
                        add(block, r*s, a*c+b*d, b*c-a*d)
    return result


def overlap(v, w):
    return marginal(v, w, ())[("", "")]


def matrix_columns(data, n):
    if isinstance(data, list):
        data = {"rows": data}
    if set(data) == {"rows"}:
        rows = data["rows"]
        require(len(rows) == 2**n, "input dimension")
        for col in zip(*rows, strict=True):
            yield column(n, [(Fraction(1), {format(i, f"0{n}b")[::-1]: a
                                            for i, a in enumerate(col)})])[0]
    else:
        require(set(data) == {"columns"}, "input schema")
        for v in data["columns"]:
            yield column(n, [(Fraction(1), v)])[0]


def belongs(original, frame, norms):
    # Compute ||x||^2 - sum |<x,f_i>|^2 / ||f_i||^2, with rational f_i.
    norm = overlap(original, original)
    require(set(norm) == {1} and norm[1][0] > 0, "zero input")
    for u, v in zip(frame, norms):
        require(set(v) == {1}, "irrational input frame")
        a, b = overlap(original, u).get(1, (0, 0))
        add(norm, 1, -Fraction(a*a+b*b, v[1][0]), 0)
    return zero(norm)


def independent(columns):
    # Exact complex independence by elimination of real and imaginary parts.
    piv = {}
    for col in columns:
        for spin in (0, 1):
            v = {}
            for i, ((r, a, b),) in col.items():
                require(r == 1, "input number field")
                v[i, 0], v[i, 1] = (a, b) if not spin else (-b, a)
            v = {k: a for k, a in v.items() if a}
            while v:
                j = min(v)
                if j not in piv:
                    piv[j] = {i: Fraction(x, v[j]) for i, x in v.items()}
                    break
                x = v[j]
                for i, y in piv[j].items():
                    v[i] = v.get(i, 0)-x*y
                    if not v[i]:
                        del v[i]
            else:
                return False
    return True


def verify(report, source=None, target=None, distance=None):
    n, k, d, K = (report[t] for t in ("qubits", "generators", "distance_at_least", "target"))
    require(all(type(a) is int for a in (n, k, d, K)), "parameter types")
    require(1 <= d <= n+1 and 0 < k <= 2**n and 2 <= K <= 2**n, "parameter range")
    require(target is None or K == target, "target dimension mismatch")
    require(distance is None or d == distance, "distance mismatch")
    ext = report["extension"]
    require(ext["verdict"] in ("constructed", "already reaches target"), "no positive claim")
    entries = report["orthogonal_frame"]
    require(len(entries) == k, "input frame length")
    addenda = set(ext) & {"added_basis", "added_superposition", "added_vector"}
    require(len(addenda) == int(k < K), "ambiguous output")
    pairs = []
    for v in [*entries, *ext.get("added_basis", [])]:
        den = ratio(v["squared_norm"])
        require(den > 0, "negative normalization")
        pairs.append(([(Fraction(1), v["vector"])], {Fraction(1): (den, 0)}))
    if "added_vector" in ext:
        v = ext["added_vector"]
        r = ratio(v["radicand"])
        x, y = map(ratio, v["squared_norm"])
        norms = {Fraction(1): (x, 0)}
        if r:
            add(norms, r, y, 0)
        pairs.append(([(Fraction(1), v["constant"]), (r, v["radical"])], norms))
    if "added_superposition" in ext:
        pairs.append(([(ratio(v["squared_coefficient"]), v["vector"])
                       for v in ext["added_superposition"]], {Fraction(1): (1, 0)}))
    require(len(pairs) == max(K, k), "wrong code dimension")
    frame, norms = [], []
    for terms, expected in pairs:
        v, den = column(n, terms)
        h = overlap(v, v)
        require(not zero(h), "zero column")
        delta = dict(h)
        for r, (a, b) in expected.items():
            add(delta, r, -a*den**2, -b*den**2)
        require(zero(delta), "wrong norm")
        require(all(zero(overlap(v, t)) for t in frame), "nonorthogonal columns")
        frame.append(v)
        norms.append(h)
    if source is not None:
        columns = list(matrix_columns(source, n))
        require(len(columns) == k and independent(columns), "input is not a basis of the stated size")
        require(all(belongs(v, frame[:k], norms[:k]) for v in columns), "input span changed")
    count = 0
    for erased in combinations(range(n), d-1):
        first = marginal(frame[0], frame[0], erased)
        for j in range(1, len(frame)):
            other = marginal(frame[j], frame[j], erased)
            for z in first.keys() | other.keys():
                residual = {}
                subtract_product(residual, first[z], norms[j], 1)
                subtract_product(residual, other[z], norms[0], -1)
                require(zero(residual), f"different marginals at {erased}")
            for i in range(j):
                block = marginal(frame[i], frame[j], erased)
                require(all(zero(q) for q in block.values()), f"transition at {erased}")
        count += 1
    require(count == comb(n, d-1), "subset count")
    return n, len(frame), d, count


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("result")
    ap.add_argument("source", nargs="?")
    ap.add_argument("-K", "--target", type=int, help="pin the requested minimum code dimension")
    ap.add_argument("-d", "--distance", type=int)
    args = ap.parse_args()
    try:
        require(args.source != "-" or args.result != "-", "standard input can be used once")
        z = verify(read(args.result), read(args.source) if args.source else None,
                   args.target, args.distance)
    except (OSError, TypeError, KeyError, IndexError, ArithmeticError, ValueError) as err:
        ap.error(str(err))
    print("Verified by erasure. Qubits %d, dimension %d, distance at least %d, subsets %d." % z)
    if args.source:
        print("The supplied original vectors span the same input subspace.")


if __name__ == "__main__":
    main()
