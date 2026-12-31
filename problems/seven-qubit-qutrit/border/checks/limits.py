"""Exact ranks in the border-rank proof. No external dependencies or data files."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def rank(rows):
    """Integer elimination. Normalize every new pivot to a primitive row."""
    pivots = {}
    for column in rows:
        v = {i: x for i, x in column.items() if x}
        while v:
            j = min(v)
            if j not in pivots:
                g = gcd(*v.values())
                pivots[j] = {i: x//g for i, x in v.items()}
                break
            u = pivots[j]
            a, b = u[j], v[j]
            g = gcd(a, b)
            a, b = a//g, b//g
            v = {i: x for i in v.keys() | u.keys()
                 if (x := a*v.get(i, 0) - b*u.get(i, 0))}
    return len(pivots)


def masks(n, weights):
    for w in weights:
        for sites in combinations(range(n), w):
            for axes in product((1, 2, 3), repeat=w):
                yield tuple(sum(1 << i for i, a in zip(sites, axes) if a & b)
                            for b in (1, 2))


def image(v, flip, phase):
    return {i ^ flip: -x if (i & phase).bit_count() % 2 else x
            for i, x in v.items()}


def even(v):
    return [image(v, *op) for op in masks(7, (0, 2))]


def simple(bits):
    # 0 and 1 are basis vectors. 2 is their sum.
    v = {0: 1}
    for j, d in enumerate(bits):
        v = {i+(k << j): x for i, x in v.items()
             for k in ([0, 1] if d == 2 else [d])}
    return v


def separated(label):
    a, b, c, d, e = label
    rows = ([(1, 0, 0)]*a + [(0, 1, 0)]*b + [(0, 0, 1)]*c
            + [(0, 1, 2)]*d + [(0, 0, 0)]*e)
    states = list(map(simple, zip(*rows)))
    cols = list(map(even, states))
    require(len(rows) == 7 and all(len(t) == 190 and rank(t) == 29 for t in cols),
            ("product ranks", label))
    joint = rank({(i, j): x for i, v in enumerate(t) for j, x in v.items()}
                 for t in zip(*cols))
    spin = []
    for i, j in combinations(range(3), 2):
        dual = {127-k: (-1)**k.bit_count()*x for k, x in states[i].items()}
        spin.append({m: sum(dual.get(k, 0)*x for k, x in v.items())
                     for m, v in enumerate(cols[j])})
    sr = rank(spin)
    require((joint, sr) == (84, 3), ("joint", label, joint, sr))
    return ["far", *label, joint, sr]


def singles(idx):
    return {1 << j: 1 for j in idx}


def ball(v, s):
    cols = even(v)
    r = rank(cols)
    return r, rank(cols + [{s ^ i: 1} for i in range(128) if i.bit_count() <= 2])-r


def cylinder(v, d):
    # Bit 6 is fixed to zero. Force a prescribed value on two more bits.
    i, j, r = {3: (3, 4, 0), 4: (4, 5, 0), 5: (0, 5, 1)}[d]
    require(max(v) < 64, "seventh site")
    cols = [image(v, *op) for op in masks(6, (0, 1, 2))]
    extra = [{k: 1} for k in range(64) if k & ((1 << i) | (1 << j)) == r]
    a = rank(cols)
    b = rank(cols + extra)
    require(a == b and len(extra) == 16, ("cylinder", v, a, b))
    return [i, j, r, a, b]


def plus_tangent(e, d, b):
    s = (1 << d)-1
    v = {s: 1, **singles(range(b)), **singles(range(d, 7-e))}
    r, low = ball(v, 0)
    r2, high = ball(v, s)
    require(r == r2, "ranks")
    data = ["II", e, d, b, r, low, high]
    if min(low, high) > 1:
        require(e == 1 and d in (3, 4, 5), data)
        return data + cylinder(v, d)
    return data


def clique(e, k, a):
    v = {(1 << i)+(1 << j): 1 for i, j in combinations(range(k), 2)}
    v.update(singles(range(k, 7-e)))
    if a:
        v[0] = a
    r, delta = ball(v, 0)
    require(delta <= 1, ("III", e, k, a, r, delta))
    return ["III", e, k, a, r, delta]


def records():
    for e in (0, 1):
        for a in range(3-e):
            for b in range(a, 3-e):
                for c in range(b, 3-e):
                    yield separated((a, b, c, 7-e-a-b-c, e))
    for e in (0, 1):
        r, delta = ball(singles(range(7-e)), 0)
        require(delta == 0, "tangent")
        yield ["W", e, r, delta]
        for d in range(2, 6):
            for b in range(d+1):
                if b+7-e-d >= 2:
                    yield plus_tangent(e, d, b)
        for k in range(2, 8-e):
            for a in ([0, 1] if k == 7-e else [0]):
                yield clique(e, k, a)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true", help="print the ordered table")
    args = parser.parse_args()
    rows = list(records())
    count = Counter(x[0] for x in rows)
    cylinders = [x for x in rows if x[0] == "II" and len(x) > 7]
    require(count == {"far": 14, "W": 2, "II": 35, "III": 13}, count)
    require(len(cylinders) == 7, cylinders)
    if args.rows:
        for row in rows:
            print(*row)
    print("14 separated triples, 2 tangent states, 35 tangent sums, 13 quadratic limits.")
    print("The 35 tangent sums use 28 ball tests and 7 cylinder tests.")
    print("SHA256", sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest())


if __name__ == "__main__":
    main()
