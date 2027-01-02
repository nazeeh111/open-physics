"""Independent rational certificate reader for one-packet moment bounds."""
import argparse
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def read(path):
    def unique(fields):
        require(len(fields) == len(dict(fields)), "duplicate JSON key")
        return dict(fields)
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def rational(x):
    require(type(x) in (str, int), "rational required")
    return F(x)


def parse(data):
    require(type(data) is dict and set(data) == {"k", "B", "sites", "witness"}, "input keys")
    k, B, rows = data["k"], data["B"], data["sites"]
    require(type(k) is int and k >= 2 and type(B) is int and B >= 1, "bad k or B")
    w = rational(data["witness"])
    require(0 <= w <= 1 and type(rows) is list and rows, "witness or inventory")
    sites = []
    for row in rows:
        require(type(row) is list and len(row) == 3, "bad triple")
        a, b, c = row
        require(type(c) is int and c > 0, "bad multiplicity")
        sites.append((rational(a), rational(b), c))
    n = sum(row[2] for row in sites)
    require(n >= k, "k exceeds degree")
    return k, n, n//k, B, sites, w


def vector(v, size):
    require(type(v) is list and len(v) == size and
            all(type(a) is int and a >= 0 for a in v), "invalid count vector")


def ceiling(s):
    return max(s[0]**2, (s[0]-1)**2)+s[1]**2


def loss(s, x):
    return 1-((x-s[0])**2+s[1]**2)/ceiling(s)


def check_reserve(sites, B, A, G):
    require(sum(A) <= 8*B and sum(G) <= 168, "oversized reserve")
    rest = [s[2]-a-g for s, a, g in zip(sites, A, G)]
    require(min(rest) >= 0, "missing reserved root")
    full = 0
    for i in range(8):
        l, r = F(i, 8), F(i+1, 8)
        # Every reserved entry counted here has modulus at most 3/4
        # throughout this cell by convexity of squared distance.
        amount = sum(a for a, s in zip(A, sites)
                     if min(loss(s, l), loss(s, r)) >= F(7, 16))
        if amount >= B:
            full += 1
            continue
        for s, c in zip(sites, rest):
            if c:
                require(loss(s, min(r, max(l, s[0]))) <= F(3, 4), "uncovered singular cell")
    for values in ([loss(s, F(0)) for s in sites], [loss(s, F(1)) for s in sites],
                   [1/ceiling(s) for s in sites]):
        total = sum(g*x for g, x in zip(G, values))
        require(all(56*x <= total for x, c in zip(values, rest) if c), "guard deficit")
    return rest, full


def natural(s):
    require(type(s) is str and s.startswith("0x") and hex(int(s, 16)) == s,
            "noncanonical integer")
    return int(s, 16)


def verify_moves(steps, sites, rest, target, d, q):
    """A null move may be certified without reconstructing its elimination."""
    mass = sum(rest)
    base = [c*target//mass for c in rest]
    den, values = mass, [c*target % mass for c in rest]
    require(type(steps) is list and len(steps) <= len(values), "too many moves")
    stages = []
    cursor = 0
    degree = len(sites)
    for t in range(d, -1, -1):
        while cursor < len(steps):
            move = steps[cursor]
            require(type(move) is list and len(move) == 3 and type(move[0]) is int,
                    "invalid move record")
            if move[0] != t:
                break
            require(type(move[2]) is list and len(move[2]) == degree, "move shape")
            unit = natural(move[1])
            x = [natural(v) for v in move[2]]
            require(unit > 0 and max(x) <= unit, "invalid fractional state")
            diff = [a*den-b*unit for a, b in zip(x, values)]
            require(sum(diff) == 0, "changed cardinality")
            live = [i for i, c in enumerate(values) if 0 < c < den]
            require(len(live) > (t+1)**2 and any(x[i] in (0, unit) for i in live),
                    "missing blocker")
            require(all(not u or 0 < a < den for a, u in zip(values, diff)),
                    "changed an integral entry")
            support = [(s, u) for s, u in zip(sites, diff) if u]
            # Values at 2j+1 different points determine the polynomial y^j.
            for j in range(1, t+1):
                for v in range(2*j+1):
                    point = F(v, 2*j)
                    require(sum(u*loss(s, point)**j for s, u in support) == 0,
                            "moment mismatch")
            den, values = unit, x
            cursor += 1
        live = sum(0 < a < den for a in values)
        require(live <= (t+1)**2, "released a moment too early")
        if t:
            stages.append((t, den, values))
    require(cursor == len(steps) and all(v in (0, den) for v in values), "unfinished rounding")
    bits = [v//den for v in values]
    # After a release, the maximum mass lost at an arbitrary nonnegative test
    # is at most the total downward movement times its largest test value.
    err = F(2*q, d+1)*F(3, 4)**d
    changed = 0
    for t, u, snapshot in stages:
        lost = sum(max(0, a-u*v) for a, v in zip(snapshot, bits))
        require(lost <= u*(t+1)**2, "discrepancy count")
        changed += sum(a != u*v for a, v in zip(snapshot, bits))
        err += F(lost, 2*t*u)*F(3, 4)**(t-1)
    require(err <= 14, "discrepancy budget")
    return [x+y for x, y in zip(base, bits)], err, changed


def verify(data, proof):
    k, n, q, B, sites, w = parse(data)
    require(type(proof) is dict and proof.get("version") == "moments-1" and
            set(proof) == {"version", "rows", "A", "G", "moves"}, "certificate keys")
    A, G, rows = proof["A"], proof["G"], proof["rows"]
    require(type(rows) is list and len(rows) == k, "packet count")
    for row in [A, G, *rows]:
        vector(row, len(sites))
    require([sum(r) for r in rows][0] == q and
            all(q <= sum(r) <= q+int(n % k != 0) for r in rows), "degree mismatch")
    counts = [c for x, y, c in sites]
    require([sum(col) for col in zip(*rows)] == counts, "changed root identity")

    # A point gives an upper bound on L. For each factor -log(1-y) <= y/(1-y).
    ys = [loss(s, w) for s in sites]
    require(max(ys) < 1, "singular witness")
    upper = sum(c*y/(2*(1-y)) for c, y in zip(counts, ys))
    require(upper <= F(2*k*B, 7), "witness does not certify the loss allowance")
    # In original coordinates the root is 2z-1. Round its radius upward.
    zmin = F(0)
    for x, y, c in sites:
        radius2 = (2*x-1)**2+4*y*y
        root = isqrt(radius2.numerator//radius2.denominator)
        radius = root+int(root*root < radius2)
        zmin += F(c, (1+radius)**2)
    first_range = upper <= 2*zmin/(2*k+zmin)
    if q <= 8*B+168:
        require(not sum(A+G) and proof["moves"] == [], "unexpected small-degree trace")
        alpha, error, d, full, changed = F(0), F(0), 0, 0, 0
    else:
        rest, full = check_reserve(sites, B, A, G)
        a = sum(A+G)
        alpha = F(q-a, n-a)
        require(0 < alpha <= F(1, k), "share")
        d = 1
        while q*3**d > 4**d:
            d += 1
        chosen, error, changed = verify_moves(proof["moves"], sites, rest, q-a, d, q)
        require(rows[0] == [i+j+h for i, j, h in zip(A, G, chosen)], "wrong first packet")
        require(error <= 28*(1-alpha), "insufficient reserve")
    return {"degree": n, "q": q, "reserve": sum(A+G), "covered_cells": full,
            "d": d, "pivots": len(proof["moves"]),
            "nonconstant_pivots": sum(step[0] > 0 for step in proof["moves"]),
            "changed_counts": changed, "fraction": str(alpha),
            "error_units_up_millionths": -((-error*10**6)//1),
            "L_upper_millionths": -((-upper*10**6)//1),
            "first_range_certified": first_range,
            "log_cost_upper_millionths": -((-(1-alpha)*upper*10**6)//1)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case")
    parser.add_argument("proof")
    args = parser.parse_args()
    print(encode(verify(read(args.case), read(args.proof))))
