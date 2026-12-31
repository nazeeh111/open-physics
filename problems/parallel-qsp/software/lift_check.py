"""Read a two-factor certificate using rational arithmetic. No optimizer imports."""
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil, isqrt, prod
from pathlib import Path


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pairs(items):
    need(len(dict(items)) == len(items), "duplicate JSON key")
    return dict(items)


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=pairs)


def integer(n, lo, hi):
    need(type(n) is int and lo <= n <= hi, "integer out of range")
    return n


def rational(x):
    need(type(x) in (str, int), "use integers or quoted fractions")
    return F(x)


def point(x):
    y = rational(x)
    need(-1 <= y <= 1, "probe outside the interval")
    return y


def fingerprint(doc):
    return sha256(json.dumps(doc, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def parse(doc):
    need(type(doc) is dict and set(doc) == {"k", "types"}, "input fields")
    integer(doc["k"], 2, 2)
    need(type(doc["types"]) is list and doc["types"], "types")
    result = []
    for row in doc["types"]:
        need(type(row) is list and len(row) == 3, "type")
        a, h = map(rational, row[:2])
        need(h >= 0, "negative squared height")
        result.append((a, h, integer(row[2], 1, 1000000)))
    need(len(set(t[:2] for t in result)) == len(result), "combine coincident types")
    need(2 <= sum(t[2] for t in result) <= 1000000, "degree limit")
    return tuple(result)


def product(values, m):
    # Avoid reducing long products at every step.
    factors = [(f, a) for f, a in zip(values, m, strict=True) if a]
    return F(prod(f.numerator**a for f, a in factors),
             prod(f.denominator**a for f, a in factors))


def values(z, x):
    return [(x-a)**2+h for a, h, _ in z]


def tangent(left, right, m, alpha):
    """AM-GM upper bound on a product of affine functions wherever all are nonnegative."""
    u = [x+alpha*(y-x) for x, y in zip(left, right, strict=True)]
    n = sum(m)
    need(n > 0 and all(v > 0 or k == 0 for v, k in zip(u, m, strict=True)),
         "invalid point of tangency")
    # Average of the affine factors divided by their values at alpha.
    bounds = [sum(k*w/v for k, w, v in zip(m, a, u, strict=True) if k)/n
              for a in (left, right)]
    need(max(bounds) >= 1, "mean ratio")
    return product(u, m) * max(bounds)**n


def norm(z, m, spec):
    need(type(spec) is list and len(spec) == 3, "norm certificate")
    x, b, tree = spec
    x = point(x)
    b = integer(b, -1, 128)
    lo = product(values(z, x), m)
    need(lo > 0, "zero lower bound")
    hi = lo if b == -1 else lo * (1 + F(1, 1 << b))
    need(type(tree) is str and tree, "norm tree")
    if tree == "E":
        need(all(not k or abs(a) <= F(1, 2) for (a, _, _), k in zip(z, m, strict=True)),
             "endpoint dominance")
        need(max(product(values(z, F(t)), m) for t in (-1, 1)) <= hi, "endpoints")
        return lo, hi
    pending = [(F(-1), F(1))]
    for code in tree:
        need(pending, "trailing norm data")
        l, r = pending.pop()
        t = (l+r)/2
        if code == "S":
            pending.extend(((t, r), (l, t)))
            continue
        need(code in "LMR", "norm code")
        left, right = values(z, l), values(z, r)
        if code == "L" or code == "R":
            alpha = F(code == "R")
        else:
            alpha = F(1, 2)
        need(tangent(left, right, m, alpha) <= hi, "failed interval bound")
    need(not pending, "incomplete norm proof")
    return lo, hi


def sector(z, spec, whole):
    """Certify b <= theta*d(a) or a failure. Use 7 < exp(2) < 37/5."""
    need(type(spec) is dict and set(spec) == {"theta", "tests"}, "geometry")
    theta = rational(spec["theta"])
    need(0 < theta < 1, "theta")
    tests = spec["tests"]
    if tests == "central":
        edge = max(abs(a) for a, _, _ in z)
        need(edge <= F(1, 3) and all(h <= theta**2*(1-3*edge)**2 for _, h, _ in z),
             "central sufficient condition")
        return "pass"
    need(type(tests) is list and len(tests) == len(z), "geometry count")
    status = "pass"
    m = tuple(t[2] for t in z)
    for (a, h, _), entry in zip(z, tests, strict=True):
        r2 = h / theta**2
        near2 = max(F(0), abs(a)-1)**2
        if entry == "auto":
            need(r2 <= near2, "exterior condition")
        elif entry == "cap":
            need(r2 > near2 + 4, "cap not exceeded")
            status = "fail"
        elif entry == "?":
            if status != "fail":
                status = "unknown"
        else:
            need(type(entry) is list and len(entry) == 2, "clearance witness")
            mode, t = entry
            t = point(t)
            def circle(x):
                return [v + r2 - (x-a)**2 for v in values(z, x)]
            if mode == "upper":
                need(r2 <= near2+4, "height cap")
                bound = tangent(circle(F(-1)), circle(F(1)), m, (t+1)/2)
                need(bound <= 7 * whole[0], "insufficient circle bound")
            else:
                need(mode == "lower" and r2 > (t-a)**2, "empty lens")
                need(product(circle(t), m)*5 > 37*whole[1], "no circle violation")
                status = "fail"
    return status


def limits(box, cap, selected, quota):
    """Feasibility conditions for a box with a single subset capacity."""
    low = sum(a for a, _ in box)
    available = sum(b-a for a, b in box)
    used = sum(box[i][0] for i in selected)
    slots = sum(box[i][1]-box[i][0] for i in selected)
    return (low <= cap <= low+available and used <= quota and
            cap-low <= available-slots+min(slots, quota-used))


def adverse(z, m, cap, selected, quota, box, u, v):
    """Minimize the squared product at two points by a capacity greedy rule."""
    at, bt = values(z, u), values(z, v)
    need(min(at+bt) > 0, "use probes away from zeros")
    counts = [l for l, _ in box]
    left = cap-sum(counts)
    room = quota-sum(counts[i] for i in selected)
    for i in sorted(range(len(z)), key=lambda j: at[j]/bt[j]):
        q = min(left, box[i][1]-counts[i])
        if i in selected:
            q = min(q, room)
            room -= q
        counts[i] += q
        left -= q
        if not left:
            break
    need(left == 0, "greedy did not fill the row")
    return product(at, counts)*product(bt, [a-b for a, b in zip(m, counts, strict=True)])


def cover(z, proof, floor, winner, own_hi):
    need(type(proof) is dict and set(proof) == {"group", "cut", "trees"}, "cover")
    m = [t[2] for t in z]
    k = sum(m)//2
    targets = proof["group"]
    need(type(targets) is list, "group")
    group = frozenset(integer(i, 0, len(z)-1) for i in targets)
    need(len(group) == len(targets), "duplicate member")
    l = integer(proof["cut"], 0, k)
    trees = proof["trees"]
    need(type(trees) is list and len(trees) == 2, "both cases required")
    box = tuple((0, h) for h in m)
    pending = [(trees[0], group, l, box),
               (trees[1], frozenset(range(len(z)))-group, k-l-1, box)]
    minimum = None
    exact = True
    count = cuts = 0
    splits = 0
    while pending:
        node, g, limit, box = pending.pop()
        if not limits(box, k, g, limit):
            need(node == "empty", "expected an empty node")
            continue
        need(type(node) is list, "node")
        if len(node) == 4:
            splits += 1
            i = integer(node[0], 0, len(z)-1)
            low, high = box[i]
            split = integer(node[1], low, high-1)
            for branch, interval in zip(node[2:], ((low, split), (split+1, high)), strict=True):
                child = box[:i]+(interval,)+box[i+1:]
                pending.append((branch, g, limit, child))
            continue
        need(len(node) in (0, 2), "leaf")
        bound = floor

        # A singleton box can contain the incumbent itself, including a
        # possible exchange of the factors. Do not compare it to a rounded
        # upper bound when proving the optimizing assignment.
        fixed = tuple(t[0] for t in box) if all(a == b for a, b in box) else None
        same = fixed is not None and (fixed == winner or all(
            x+y == z for x, y, z in zip(fixed, winner, m, strict=True)))
        if node:
            x, y = map(point, node)
            if fixed is None:
                value = adverse(z, m, k, g, limit, box, x, y)
            else:
                value = product(values(z, x), fixed)*product(
                    values(z, y), [v-u for v, u in zip(m, fixed, strict=True)])
            bound = max(bound, value)
            cuts += 1
        exact = exact and (same or bound >= own_hi)
        minimum = bound if minimum is None else min(minimum, bound)
        count += 1
    need(minimum is not None, "no feasible assignment")
    return minimum, count, cuts, splits, exact


def verify(doc, proof, exact=False, require_sector=False):
    z = parse(doc)
    need(type(proof) is dict and set(proof) ==
         {"input", "rounds", "bits", "row", "peaks", "cover", "geometry"}, "proof fields")
    need(proof["input"] == fingerprint(doc), "input binding")
    precision = integer(proof["bits"], 1, 128)
    integer(proof["rounds"], 0, 10**8)
    total = tuple(t[2] for t in z)
    row = proof["row"]
    need(type(row) is list and len(row) == len(z), "row")
    row = tuple(integer(x, 0, m) for x, m in zip(row, total, strict=True))
    need(sum(row) == sum(total)//2, "first factor degree")
    other = tuple(k-x for x, k in zip(row, total, strict=True))
    pk = proof["peaks"]
    need(type(pk) is list and len(pk) == 3, "three norms")
    whole, first, second = (norm(z, m, v) for m, v in zip((total, row, other), pk, strict=True))
    need(all(v[1] in {-1, precision} for v in pk), "inconsistent precision")
    status = sector(z, proof["geometry"], whole)
    need(not require_sector or status == "pass", "clearance condition not proved")
    upper = first[1]*second[1]
    lower, leaves, cuts, splits, winner = cover(
        z, proof["cover"], whole[0], row, upper)
    need(splits == proof["rounds"], "counted steps")
    need(lower <= upper, "empty cost interval")
    winner = winner or upper == whole[0]
    need(not exact or winner, "no proof of exact optimality")
    return {"lo": max(F(1), lower/whole[1]), "hi": upper/whole[0],
            "gap": upper/lower, "optimal": winner, "sector": status,
            "leaves": leaves, "cuts": cuts, "trials": ceil(73780*(upper/whole[0])**2)}


def decimal(v, up=False, root=False, digits=12):
    b = 10**digits
    s = (v.numerator*(b*b if root else b))//v.denominator
    a = isqrt(s) if root else s
    if up and (a*a if root else a)*v.denominator < v.numerator*(b*b if root else b):
        a += 1
    return str(a//b)+"."+str(a % b).zfill(digits)


def show(report):
    print("K", decimal(report["lo"], root=True), decimal(report["hi"], True, root=True),
          "optimal", report["optimal"], "sector", report["sector"], "cuts", report["cuts"],
          "leaves", report["leaves"], "sufficient trials", report["trials"])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("proof", type=Path)
    p.add_argument("--exact", action="store_true")
    p.add_argument("--sector", action="store_true")
    a = p.parse_args()
    show(verify(read(a.input), read(a.proof), a.exact, a.sector))
