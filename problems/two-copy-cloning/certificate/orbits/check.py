#!/usr/bin/env python3
"""Verify the short squares and signed equations with integer arithmetic.

The two lists in base.json.gz are derived data from the published short
comparison. Their signed digests are checked again before use.
"""
import argparse
import gzip
import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import ceil
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
INPUT = "39ee2e7dfee5ceb5baca1a393ee80460a2d5522f5c724fe886cdcdcccc9a1072"
BASE = "037a5fedfe09642ae19eed6670411efe7aa066ed12c3638c4f7410732c625de3"
PRIOR = "fbfc2e7deb92432aedc44042351cfc8cd205056e49945389b2102dba47566aaf"
CUT = Q("0.57488965882107157466")
MASSES = Q("0.21895"), Q("0.23498041")
H = Q("1.061997")
MULTIPLIER = Q("0.99999957618")


def previous(short, problem, path):
    """Check the cached lists and recover all five long charges."""
    check, inc = short["require"], short["INC"]
    raw = path.read_bytes()
    check(sha256(raw).hexdigest() == BASE, "previous coefficient file")
    pair = [{}, {}]
    for (x, y, a, b), c, t in json.loads(gzip.decompress(raw)):
        key = (x, y, tuple(a), tuple(b))
        for group, value in zip(pair, (c, t)):
            check(type(value) is int and key not in group, "base entry")
            if value:
                group[key] = value
    check([inc["digest"](g) for g in pair] == short["SIGNED"], "prior lists")
    raw = (problem / "checks/interval-short.json").read_bytes()
    check(sha256(raw).hexdigest() == PRIOR, "previous receipt digest")
    record = json.loads(raw)
    tail = record["tail_charges"]
    check(record["signed_sha256"] == short["SIGNED"], "previous receipt")
    for z, row in zip((4*short["CUT"], short["ELL"]), record["tables"], strict=True):
        old, den = short["evaluate"](pair, z)
        diag, fees, _ = inc["totals"](old)
        expected = diag + [v + 81*den*r for v, r in zip(fees, tail, strict=True)]
        check(row == {"lambda": str(z), "scale": short["SCALE"]*den,
                      "integers": expected}, "previous totals")
    return pair, tail


def identify(data):
    """Check rule shapes before the inherited Pauli routines check their algebra."""
    for rule, weight in data["eq"]:
        op, *body = rule
        if type(weight) is not int:
            raise ValueError("integer multiplier required")
        if op == "skew":
            x, a, b = body
            word = a+b
            if len(word) > 4 and not (len(word) == 5 and word[0]//16 == x == word[-1]//16):
                raise ValueError("long stationarity word")
        elif op in ("trial", "diff", "eig"):
            key, *index = body
            if len(key) != 4 or len(key[2])+len(key[3]) > 4:
                raise ValueError("short moment required")
            if op == "eig":
                if index:
                    raise ValueError("no index on a difference")
            elif len(index) != 1 or type(index[0]) is not int:
                raise ValueError("one integer index required")
            elif op == "trial" and index[0] not in (-1, 1):
                raise ValueError("orientation")
            elif op == "diff" and index[0] < 0:
                raise ValueError("negative derivative index")
        else:
            raise ValueError("unknown equation")


def contributions(short, data):
    """Return the coefficients of C^{-1}(f + E(z-ell)g) that are added."""
    inc = short["INC"]
    core = inc["C"]
    check = short["require"]
    E, ell, C = short["E"], short["ELL"], short["SCALE"]
    check(E == 10**12 and C == 81*10**60 and ell*E == int(ell*E), "comparison units")
    check(set(data) == {"blocks", "eq"}, "input fields")
    identify(data)
    # Each row denotes the group average with the two recorded axis weights.
    # Group both averages of 36 terms by the relative permutation.
    check(C % (36**2*10**23) == 0, "orbit units")
    # Group equal right rows across blocks. At most 36 moves of one row
    # are active, so a small cache suffices regardless of the number of columns.
    tasks = defaultdict(list)
    pair = lru_cache(maxsize=10000)(core["entry"])
    gram = Counter()
    for kind, descriptors, matrix in data["blocks"]:
        check(kind == "orbit", "block kind")
        for (x, p, q), i, j in descriptors:
            check(len(p)+len(q) <= 2, "short row")
            check(all(type(v) is int and 0 <= v < 4 for v in (i, j)), "axis weights")
        rows = [(core["checked_row"](r), i, j) for r, i, j in descriptors]
        check(len(rows) == len(matrix) > 0, "height")
        check(matrix[0] and all(len(row) == len(matrix[0]) for row in matrix), "width")
        check(all(type(v) is int for row in matrix for v in row), "integer factors")
        for j, (right, c, d) in enumerate(rows):
            tasks[right].append((rows, matrix, j, c, d))
    for right, entries in tasks.items():
        pair.cache_clear()
        for rows, matrix, j, c, d in entries:
            for i in range(j+1):
                left, a, b = rows[i]
                dot = inc["dot"](matrix[i], matrix[j])
                if dot:
                    m = dot*(1 if i == j else 2)
                    for moved, weight in core["relative_orbit"](right, a, b, c, d):
                        key, sign = pair(left, moved)
                        if sign:
                            gram[key] += m*weight*sign
    pair.cache_clear()

    # Multiply the displayed equations by 10^22 to clear trial denominators.
    # The new signed equation multipliers are in units 10^{-19}.
    fixed, rate = Counter(), Counter()
    eq = data["eq"]
    inc["vlin"](fixed, {"linear": [0]*5, "eq": eq}, int(E*ell))
    for k in fixed:
        fixed[k] *= C//10**41
    for rule, y in eq:
        if rule[0] == "trial":
            rate[core["checked_key"](rule[1])] -= 16*y*(C//10**31)
    for k, v in gram.items():
        fixed[k] += v*(C//(36**2*10**23))
    return fixed, rate


def scaled(pair):
    """Keep the original common denominator after scaling the new terms."""
    a, b = MULTIPLIER.numerator, MULTIPLIER.denominator
    if a <= 0 or any(v % b for row in pair for v in row.values()):
        raise ValueError("invalid multiplier or comparison units")
    return tuple(Counter({k: a*(v//b) for k, v in row.items() if v}) for row in pair)


def check(short, inputs, tail, data, cut, masses, h):
    """Test the starting point and an upper slope on the whole mass segment."""
    require, inc = short["require"], short["INC"]
    E, ell, C = short["E"], short["ELL"], short["SCALE"]
    cut, h = Q(cut), Q(h)
    lo, hi = map(Q, masses)
    z = 4*cut
    require(Q("2.29955863") <= z < 4*short["CUT"] < ell, "comparison interval")
    require(0 <= lo <= hi <= Q(1, 2) and h > 0, "masses and tangent")
    theta = 2*(z-1)-Q(16, 9)
    require(lo <= theta/(2*(theta+Q(369, 350))), "lower mass bound")
    # Apply the three-vector estimate to the end vector scaled by 2n.
    L, n, t = Q(23, 9), Q(47, 20), Q("1.29955863")
    k = (L+Q(1, 4))/(L**2-Q(1, 4))
    d = (2*n-1)*(t-Q(1, 4))-n*n*k
    require(L > t and n > Q(1, 2) and d > 0, "mass signs")
    require(hi >= (L-t)/(2*(L-t+d)), "upper mass bound")
    require(len(tail) == 5 and all(type(x) is int and x >= 0 for x in tail),
            "five tail charges")
    extra, rate = scaled(contributions(short, data))
    extra.update(inputs[0])
    rate.update(inputs[1])
    net = [{k: v for k, v in x.items() if v} for x in (extra, rate)]
    require(all(len(a)+len(b) <= 4 for u in net for _, _, a, b in u),
            "short comparison")

    def table(terms, scale, fees, target):
        diag, charges, _ = inc["totals"](Counter(terms))
        amount = diag+[u+v for u, v in zip(charges, fees, strict=True)]
        a, b, p, q, r, s, t = [Q(x, scale) for x in amount]
        left, right = a+p+(q*h+r)/4, b+s+q/(4*h)+t/2
        up = [ceil(10**20*w) for w in (left, right)]
        tests = []
        for m in (lo, hi):
            n = Q(1, 2)-m
            value = a*m+b*n+p*m+q*(m*h+n/h)/4+r*m/4+s*n+t*n/2
            rounded = (m*up[0]+n*up[1])/10**20
            require(value == m*left+n*right <= rounded < target, "strict bound")
            tests.append(str(value-target))
        return {"scale": scale, "integers": amount, "ceilings": up, "residuals": tests}

    points = []
    for endpoint in (z, ell):
        values, den = short["evaluate"](net, endpoint)
        fees = [81*den*v for v in tail]
        item = table(values, C*den, fees, endpoint)
        points.append(dict(item, **{"lambda": str(endpoint)}))
    slope = table(net[1], C//E, [0]*5, Q(1))
    return {
        "cut": str(cut), "multiplier": str(MULTIPLIER), "masses": [str(lo), str(hi)], "h": str(h),
        "center": str(ell), "tables": points, "slope": slope,
        "terms": [len(x) for x in net],
        "signed_sha256": [inc["digest"](x) for x in net],
    }


def structure(data):
    """Match the published block counts and the five-letter cancellations."""
    shapes = [(len(rows), len(M[0])) for _, rows, M in data["blocks"]]
    if shapes != [(256, 16), (244, 16), (244, 16), (198, 16),
                  (44, 6), (44, 6), (26, 6), (26, 6), (2, 2)]:
        raise ValueError("published matrix sizes")
    counts = Counter(rule[0] for rule, _ in data["eq"])
    if counts != {"trial": 679, "eig": 17, "skew": 196, "diff": 1389}:
        raise ValueError("equation counts")
    longer = 0
    for rule, _ in data["eq"]:
        if rule[0] == "skew":
            _, x, a, b = rule
            word = a+b
            if len(word) > 4:
                if not (len(word) == 5 and word[0]//16 == x == word[-1]//16):
                    raise ValueError("stationarity at both ends")
                longer += 1
    if longer != 104:
        raise ValueError("five-letter count")


def result(problem, base, columns):
    short = run_path(str(problem / "certificate/short/check.py"))
    pair, tail = previous(short, problem, base)
    raw = columns.read_bytes()
    short["require"](sha256(raw).hexdigest() == INPUT, "columns digest")
    data = json.loads(gzip.decompress(raw))
    structure(data)
    report = check(short, pair, tail, data, CUT, MASSES, H)
    report["input_sha256"] = INPUT
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--problem", type=Path, default=HERE.parents[1])
    cli.add_argument("--base", type=Path, default=HERE / "base.json.gz")
    cli.add_argument("--columns", type=Path, default=HERE / "columns.json.gz")
    args = cli.parse_args()
    print(json.dumps(result(args.problem, args.base, args.columns), indent=2))


if __name__ == "__main__":
    main()
