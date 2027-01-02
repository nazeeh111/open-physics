"""Check group sizes, separation at every real center and all dyadic moments.

Only the Python standard library is needed. The verifier does not import the
partitioner. Each occurrence is a distinct list index, even at ties.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt, lcm
from pathlib import Path
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _object(pairs):
    record = dict(pairs)
    require(len(record) == len(pairs), "duplicate JSON key")
    return record


def _reject(value):
    raise ValueError("JSON numbers must be integers")


def decode(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=_object,
                      parse_float=_reject, parse_constant=_reject)


def encode(record):
    return json.dumps(record, separators=(",", ":"), sort_keys=True)


def _rational(value):
    if type(value) is int:
        return Q(value)
    require(type(value) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", value),
            "expected an integer or a rational string")
    return Q(value)


def read_case(raw):
    obj = decode(raw)
    require(type(obj) is dict and set(obj) == {"points", "sizes"}, "invalid input fields")
    sizes, rows = obj["sizes"], obj["points"]
    require(type(sizes) is list and sizes and type(rows) is list,
            "expected two nonempty arrays")
    require(all(type(a) is int and a > 0 for a in sizes), "nonpositive or noninteger size")
    require(max(sizes) <= 2*min(sizes) and sum(sizes) == len(rows), "invalid sizes")
    points = []
    for row in rows:
        require(type(row) is list and len(row) == 2, "expected two coordinates per row")
        x, h = map(_rational, row)
        require(h >= 0, "negative squared height")
        points.append((x, h))
    digest = sha256(encode(obj).encode("ascii")).hexdigest()
    return points, sizes, digest


def _branch(a, b, w):
    """On D_a >= D_b, test D_w <= 4 D_a identically in real X.

    D_a = X^2 - 2 a[0] X + a[1]. The branch is e X + f >= 0.
    The concave difference -3 X^2 + 2 t X + v peaks at t/3
    or at the branch boundary. All comparisons are integer.
    """
    e, f = 2*(b[0]-a[0]), a[1]-b[1]
    t, v = 4*a[0]-w[0], w[1]-4*a[1]
    if e*t + 3*f >= 0:
        return t*t + 3*v <= 0
    if e == 0:
        return True  # empty branch
    return -3*f*f - 2*t*e*f + v*e*e <= 0


def _neighbors(order, pos):
    """Try closer ranks first. Every other index eventually occurs."""
    for r in range(1, len(order)):
        if pos+r < len(order):
            yield order[pos+r]
        if pos >= r:
            yield order[pos-r]


def pair_proof(points, labels, groups):
    scale = lcm(*(x.denominator for p in points for x in p))
    loc = [(int(x*scale), int((x*x+h)*scale**2)) for x, h in points]
    by_color = defaultdict(list)
    for i, point in enumerate(loc):
        if point[1] <= 10000*scale**2:
            by_color[labels[i]].append(i)
    order = sorted(range(len(loc)), key=loc.__getitem__)
    rank = {i: r for r, i in enumerate(order)}
    pairs, incidences, example = 0, 0, None
    for members in by_color.values():
        for i, j in combinations(members, 2):
            a, b = loc[i], loc[j]
            witnesses = [i, j]
            if groups > 4:
                for k in _neighbors(order, rank[i]):
                    if k == j:
                        continue
                    if _branch(a, b, loc[k]) and _branch(b, a, loc[k]):
                        witnesses.append(k)
                        if 2*len(witnesses) >= groups:
                            break
            require(2*len(witnesses) >= groups, f"insufficient witnesses for pair {i},{j}")
            if example is None:
                example = {"pair": [i, j], "witnesses": witnesses}
            pairs += 1
            incidences += len(witnesses)
    return {"pairs": pairs, "witnesses": incidences, "example": example}


def _coordinate_bounds(x, y2, scale, ix, iy, unit):
    """Enclose local coordinates by integers in units of 1/unit."""
    m = scale*unit
    x0, xr = divmod(x.numerator*m, x.denominator)
    y0 = isqrt(y2.numerator*m*m // y2.denominator)
    yr = y0*y0*y2.denominator != y2.numerator*m*m
    u = x0-ix*unit
    v = y0-iy*unit
    return u, v, u+int(xr != 0), v+int(yr)


def moment_proof(points, sizes, labels):
    # Visit actual occupied cells. Descend only when positions differ.
    n = len(points)
    unit = 10**9*n
    charts = [[], []]
    for (x, y2), k in zip(points, labels):
        m = x*x+y2
        if m <= 10000:
            charts[0].append(((x+128)/256, y2/65536, k))
        else:
            charts[1].append(((1+x/m)/2, y2/(4*m*m), k))
    stack = [(p, 1, 0, 0) for p in charts if p]
    num, cells = 0, 0
    while stack:
        group, scale, ix, iy = stack.pop()
        cells += 1
        bounds = defaultdict(lambda: [[0]*6, [0]*6])
        children = defaultdict(list)
        for p in group:
            u, v, U, V = _coordinate_bounds(*p[:2], scale, ix, iy, unit)
            require(0 <= u <= U <= unit and 0 <= v <= V <= unit, "cell arithmetic")
            lo, hi = bounds[p[2]]
            for row, x, y in ((lo, u, v), (hi, U, V)):
                for j, term in enumerate((unit*unit, unit*x, unit*y, x*x, x*y, y*y)):
                    row[j] += term
            # unit is even, so these floors identify half-open children exactly.
            child = (2*ix + int(2*u >= unit), 2*iy + int(2*v >= unit))
            children[child].append(p)
        for j in range(6):
            lower = sum(lo[j] for lo, _ in bounds.values())
            upper = sum(hi[j] for _, hi in bounds.values())
            for k, size in enumerate(sizes):
                lo, hi = bounds[k]
                num = max(num, size*upper - n*lo[j], n*hi[j] - size*lower)
        # In a single-site cell the count bound controls all descendants.
        if any(p[:2] != group[0][:2] for p in group):
            stack.extend((child, 2*scale, a, b) for (a, b), child in children.items())
    den = n*unit*unit
    require(num <= 40*den, "moment bound exceeds 40")
    return {"cells": cells, "moment_upper_millionths": (10**6*num+den-1)//den}


def prove(points, sizes, labels):
    require(type(labels) is list and len(labels) == len(points), "label length")
    require(all(type(k) is int and 0 <= k < len(sizes) for k in labels), "bad label")
    require(Counter(labels) == dict(enumerate(sizes)), "wrong group counts")
    return {**pair_proof(points, labels, len(sizes)), **moment_proof(points, sizes, labels)}


def verify(case_raw, proof_raw):
    points, sizes, digest = read_case(case_raw)
    record = decode(proof_raw)
    fields = {"format", "input_sha256", "labels", "proof"}
    require(type(record) is dict and set(record) == fields, "invalid certificate fields")
    require(record["format"] == "sparse-disk-1", "wrong format")
    require(record["input_sha256"] == digest, "different input")
    rebuilt = prove(points, sizes, record["labels"])
    require(encode(record["proof"]) == encode(rebuilt), "incorrect proof summary")
    return rebuilt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        result = verify(args.case.read_bytes(), args.certificate.read_bytes())
    except (OSError, ValueError, RecursionError) as exc:
        parser.error(str(exc))
    print("verified", encode(result))
