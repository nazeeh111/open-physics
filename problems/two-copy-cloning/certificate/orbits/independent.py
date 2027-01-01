#!/usr/bin/env python3
"""Independent replay by direct insertion at two rational points.

The canonical moment and differentiated rotation rules come from the previous
proof. All column products, group coefficients and totals are recomputed here.
"""
import argparse
import gzip
import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, lru_cache
from hashlib import sha256
from itertools import permutations, product
from math import ceil
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
INPUT = "39ee2e7dfee5ceb5baca1a393ee80460a2d5522f5c724fe886cdcdcccc9a1072"
BASE = "037a5fedfe09642ae19eed6670411efe7aa066ed12c3638c4f7410732c625de3"
PRIOR = "fbfc2e7deb92432aedc44042351cfc8cd205056e49945389b2102dba47566aaf"
C, E = 81*10**60, 10**12
CUT, CENTER, H = map(Q, ("0.57488965882107157466", "2.2995589464", "1.061997"))
MASSES = Q(4379, 20000), Q(23498041, 10**8)
MU = Q(49999978809, 50000000000)
PAIRS = [(0, 0), (0, 1), (0, 3), (1, 1), (1, 2)]
GROUP = tuple(product(((0,)+p for p in permutations(range(1, 4))), repeat=2))


def weight(code, p):
    if code == 0:
        return 1
    if code == 1:
        return (2 if p[1] == 1 else -1)
    if code == 2:
        return (0, 0, 1, -1)[p.index(1)]
    if code == 3:
        return 1 if p[1:] in ((1, 2, 3), (2, 3, 1), (3, 1, 2)) else -1
    raise ValueError("unknown axis weight")


@cache
def relative(a, b, c, d):
    total = Counter()
    for p, q in GROUP:
        left = weight(a, p)*weight(b, q)
        if not left:
            continue
        for r, s in GROUP:
            right = weight(c, r)*weight(d, s)
            if right:
                u = tuple(p.index(x) for x in r)
                v = tuple(q.index(y) for y in s)
                total[u, v] += left*right
    return [(g, w) for g, w in total.items() if w]


def rotate(row, g):
    def rename(w):
        p, q = g
        return tuple((x//16)*16+4*p[(x//4)%4]+q[x%4] for x in w)
    i, a, b = row
    return i, rename(a), rename(b)


@cache
def moves(row, a, b, c, d):
    out = Counter()
    for g, w in relative(a, b, c, d):
        out[rotate(row, g)] += w
    return [(u, k) for u, k in out.items() if k]


def squares(data, plain, checked):
    """Return the integer coefficients before division by 1296 times 10^23."""
    pair = lru_cache(maxsize=10000)(plain)
    tasks = defaultdict(list)
    out = Counter()
    for kind, desc, F in data["blocks"]:
        if kind != "orbit" or not desc or len(desc) != len(F):
            raise ValueError("orbit block")
        require(all(type(j) is int and 0 <= j <= 3
                    for _, a, b in desc for j in (a, b)), "weights")
        require(all(len(u)+len(v) <= 2 for (_, u, v), a, b in desc), "long row")
        require(all(row and all(type(c) is int for c in row) for row in F), "integer columns")
        rows = [(checked(row), a, b) for row, a, b in desc]
        for i, (v, c, d) in enumerate(rows):
            tasks[v].append((rows, F, i, c, d))
    for v, requests in tasks.items():
        pair.cache_clear()
        for rows, F, i, c, d in requests:
            for j, (u, a, b) in enumerate(rows[:i+1]):
                scale = sum(x*y for x, y in zip(F[i], F[j], strict=True))
                if scale:
                    size = scale*(1 if i == j else 2)
                    for w, weight in moves(v, a, b, c, d):
                        key, sign = pair(u, w)
                        if sign:
                            out[key] += size*sign*weight
    return out


def physical(old, u, v):
    """Count the referee signs letter by letter while sorting both players."""
    x, a, b = u
    y, c, d = v
    stacks = [[], []]
    sign = 1
    for player, word in ((1, b[::-1]), (0, a[::-1]), (0, c), (1, d)):
        for letter in word:
            if not player:
                for before in stacks[1]:
                    for place in (4, 1):
                        i, j = (letter//place)%4, (before//place)%4
                        if i and j and i != j:
                            sign *= -1
            stack = stacks[player]
            q = letter//16
            if stack and stack[-1]//16 == q:
                mask = letter ^ stack.pop()
                if mask:
                    stack.append(16*q + mask)
            else:
                stack.append(letter)
    k, s = old["moment"](x, y, *map(tuple, stacks))
    return k, s*sign


def require(condition, label):
    if not condition:
        raise ValueError(label)


def integer(q):
    require(q == int(q), "nonintegral entry")
    return int(q)


def digest(values):
    text = "".join(f"{key} {v}\n" for key, v in sorted(values.items()) if v)
    return sha256(text.encode("ascii")).hexdigest()


def totals(terms, scale, tail, target):
    fees = list(map(lambda v: Q(v, 10**60), tail))
    a = terms[0, 0, (), ()]
    b = terms[1, 1, (), ()]
    for (x, y, p, q), value in terms.items():
        require(not value or len(p)+len(q) <= 4, "word length")
        if (p or q or x != y) and value:
            fees[PAIRS.index((x, y))] += abs(value)
    cells = [integer(scale*x) for x in [a, b, *fees]]
    p, q, r, s, t = fees
    A, B = a+p+(H*q+r)/4, b+s+q/(4*H)+t/2
    residuals = []
    for m in MASSES:
        n = Q(1, 2)-m
        w = (m, (H*m+n/H)/4, m/4, n, n/2)
        upper = a*m+b*n+sum(x*y for x, y in zip(fees, w, strict=True))
        require(upper == A*m+B*n < target, "upper comparison")
        residuals.append(str(upper-target))
    return dict(scale=scale, integers=cells, ceilings=[ceil(10**20*x) for x in (A, B)],
                residuals=residuals)


def result(problem, base, columns):
    prior = problem / "certificate/short/second.py"
    second = run_path(str(prior))
    old = second["old"]
    record = (problem / "checks/interval-short.json").read_bytes()
    require(sha256(record).hexdigest() == PRIOR, "previous record")
    receipt = json.loads(record)
    base_raw = base.read_bytes()
    require(sha256(base_raw).hexdigest() == BASE, "previous data")
    rows = json.loads(gzip.decompress(base_raw))
    lists = [Counter(), Counter()]
    for (x, y, a, b), v, w in rows:
        key = x, y, tuple(a), tuple(b)
        lists[0][key], lists[1][key] = v, w
    require(list(map(digest, lists)) == receipt["signed_sha256"], "prior digests")
    raw = columns.read_bytes()
    require(sha256(raw).hexdigest() == INPUT, "columns digest")
    g = json.loads(gzip.decompress(raw))
    require(set(g) == {"blocks", "eq"}, "data keys")
    gram = squares(g, lambda u, v: physical(old, u, v), old["checked_row"])

    def at(z):
        # Compute every insertion directly, without using an equation slope.
        coeff = Counter()
        for key in lists[0]:
            coeff[key] = (lists[0][key]+E*(z-CENTER)*lists[1][key])/C
        for key, v in gram.items():
            coeff[key] += MU*Q(v, 1296*10**23)
        for key, v in second["weights"](g["eq"], z).items():
            coeff[key] += MU*Q(v, 10**19)
        return coeff

    z = 4*CUT
    near, far = at(z), at(CENTER)
    deriv = Counter({k: (far[k]-near[k])/(CENTER-z) for k in set(near) | set(far)})
    net = [{k: integer(C*v/d) for k, v in data.items() if v}
           for data, d in ((far, 1), (deriv, E))]
    points = []
    for target, terms in ((z, near), (CENTER, far)):
        scale = C*(E*(target-CENTER)).denominator
        tab = totals(terms, scale, receipt["tail_charges"], target)
        tab["lambda"] = str(target)
        points.append(tab)
    slope = totals(deriv, C//E, [0]*5, Q(1))

    # Check both constraints from the three-question comparison.
    for L, n, m in [(Q(8, 9), Q(1, 2), MASSES[0]), (Q(23, 9), Q(47, 20), MASSES[1])]:
        t = Q("1.29955863")
        require(1+t <= z < CENTER and MU > 0, "interval and multiplier")
        k = (4*L+1)/(4*L**2-1)
        require((L-t)*(Q(1, 2)-m) < ((2*n-1)*(t-Q(1, 4))-n**2*k)*m, "mass endpoint")
    # Check the short table and the arithmetic used in the paper.
    A, B = Q("4.59911728203675700062"), Q("4.59911726040027268759")
    require(points[0]["ceilings"] == [10**20*A, 10**20*B], "rounded values")
    m = MASSES[1]
    require(A > B and A*m+B*(Q(1, 2)-m)-z == Q("-1.06422577e-20"), "paper margin")
    require([ceil(Q(x, 10**17)) for x in slope["ceilings"]] == [153, 124],
            "rounded slopes")
    return dict(cut=str(CUT), multiplier=str(MU), masses=list(map(str, MASSES)), h=str(H),
                center=str(CENTER), tables=points, slope=slope, input_sha256=INPUT,
                terms=list(map(len, net)), signed_sha256=list(map(digest, net)))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--problem", type=Path, default=HERE.parents[1])
    cli.add_argument("--base", type=Path, default=HERE / "base.json.gz")
    cli.add_argument("--columns", type=Path, default=HERE / "columns.json.gz")
    args = cli.parse_args()
    print(json.dumps(result(args.problem, args.base, args.columns), indent=2))


if __name__ == "__main__":
    main()
