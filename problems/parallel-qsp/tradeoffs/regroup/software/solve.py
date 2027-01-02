"""Construct dyadic covers for every split size of one fixed packet assignment."""
import argparse
from fractions import Fraction as Q
from functools import cmp_to_key, lru_cache
from itertools import product
from math import ceil, comb, floor, lcm, prod
import json
from pathlib import Path

from packet_io import digest, problem, rational, read, require


def normalize(row, a, b):
    """Clear denominators after substituting x=a+(b-a)t. Overall scales cancel."""
    for x, h in row:
        u, v = a-x, b-a
        w = lcm(u.denominator, v.denominator, h.denominator)
        yield int(w*u), int(w*v), int(w*w*h)


def bernstein(packet, j, n, weights):
    """Integer convolution on the cell [j/n, (j+1)/n]."""
    row = [1]
    for u, v, h in packet:
        l = n*u+j*v
        r = l+v
        s = n*n*h
        c0, c1, c2 = l*l+s, 2*(l*r+s), r*r+s
        out = [0]*(len(row)+2)
        for i, val in enumerate(row):
            out[i] += val*c0
            out[i+1] += val*c1
            out[i+2] += val*c2
        row = out
    return [t*w for t, w in zip(row, weights, strict=True)]


def padded(row, lift):
    """Geometric envelope, with the smaller ratio rounded upwards on a grid."""
    if row[0] < row[-1]:
        return padded(row[::-1], lift)[::-1]
    high = max(row)
    m = len(row)-1
    # Choose the tightest constraint on the downward affine slope.
    j = 1
    for i in range(2, m+1):
        if j*(high-row[i]) < i*(high-row[j]):
            j = i
    den = j*high+m*(high-row[j])
    index = (j*high*lift+den-1)//den
    return high*lift, high*index


def ordered(left, right):
    """One zero-safe ratio sort yields all requested cardinalities."""
    (a, ad), (b, bd) = left, right
    d = len(a)
    if any(not x and not y for x, y in zip(a, b)):
        return [Q(0)]*(d//2), list(range(d))

    def compare(i, j):
        return a[j]*b[i]-a[i]*b[j]

    order = sorted(range(d), key=cmp_to_key(compare))
    suffix = [b[i] for i in order]
    for j in range(d-2, -1, -1):
        suffix[j] *= suffix[j+1]
    prefix, values = 1, []
    for p in range(1, d//2+1):
        prefix *= a[order[p-1]]
        values.append(Q(prefix*suffix[p], ad**p*bd**(d-p)))
    return values, order


def whole(vector):
    nums, den = vector
    return Q(prod(nums), den**len(nums))


def solve(data, tolerance=Q(1, 10000), limit=30000):
    a, b, source = problem(data)
    require(type(tolerance) is Q and 0 < tolerance <= 1, "tolerance outside (0,1]")
    rows = tuple(tuple(normalize(row, a, b)) for row in source)
    d, m = len(rows), 2*len(rows[0])
    k, slack = d//2, 1+tolerance/4
    # Opposite monotonicities force a maximizing x to an endpoint.
    increasing = sum(all(t <= a for t, _ in row) for row in source)
    decreasing = sum(all(t >= b for t, _ in row) for row in source)
    edge = increasing+decreasing == d and min(increasing, decreasing) >= k
    divisors = [comb(m, j) for j in range(m+1)]
    # Fixed-point rounding of endpoint ratios costs at most 2/lift per packet.
    lift = 1 << ceil(1024*d/tolerance).bit_length()
    common = lcm(*divisors)
    weights = [common//w for w in divisors]

    @lru_cache(maxsize=4096)
    def bounds(cell):
        l, r = cell
        n = max(l.denominator, r.denominator)
        j = int(l*n)
        cols = [padded(bernstein(row, j, n, weights), lift) for row in rows]
        return tuple((z, n**m*common*lift) for z in zip(*cols))

    @lru_cache(maxsize=4096)
    def point(x):
        j, n = x.as_integer_ratio()
        return (tuple(prod((n*u+j*v)**2+n*n*h for u, v, h in row)
                      for row in rows), n**m)

    used = 0
    lo, hi = [Q(0)]*(k+1), [Q(0)]*(k+1)
    witness = [None]*(k+1)
    trees = [[], []]

    def sample(x):
        value = whole(point(x))
        if value > lo[0]:
            lo[0], witness[0] = value, x

    @lru_cache(maxsize=8192)
    def test(x, y):
        values, order = ordered(point(x), point(y))
        for p, value in enumerate(values, 1):
            if value > lo[p]:
                lo[p], witness[p] = value, [str(a+(b-a)*x), str(a+(b-a)*y),
                                             sorted(order[:p])]

    def cover(box, two, depth=0):
        nonlocal used
        used += 1
        if used > limit or depth > 180:
            raise ArithmeticError("cover budget exhausted; no certificate produced")
        if two:
            first = unit if edge else box[0]
            for x, y in product(first, box[-1]):
                test(x, y)
            xs = map(point, unit) if edge else bounds(first)
            corners = (ordered(u, v)[0] for u, v in product(xs, bounds(box[-1])))
            upper = [max(vals) for vals in zip(*corners)]
            start = 1
        else:
            for x in box[0]:
                sample(x)
            upper = [max(map(whole, bounds(box[0])))]
            start = 0
        if all(u <= slack*lo[p] for p, u in enumerate(upper, start)):
            trees[two].append(".")
            for p, u in enumerate(upper, start):
                hi[p] = max(hi[p], u)
            return
        trees[two].append("*")
        axis = depth % len(box)
        l, r = box[axis]
        mid = (l+r)/2
        for pair in [(l, mid), (mid, r)]:
            cover(box[:axis]+(pair,)+box[axis+1:], two, depth+1)

    grid = [Q(i, 4) for i in range(5)]
    for x in grid:
        sample(x)
    # At most n real zeros. Seed a positive sample even on a vanishing grid.
    if not lo[0]:
        n = d*len(rows[0])
        for i in range(n+1):
            sample(Q(i, n))
            if lo[0]:
                break
    unit = (Q(0), Q(1))
    cover((unit,), False)
    for x, y in product(dict.fromkeys([*grid, witness[0]]), repeat=2):
        test(x, y)
    cover((unit,) if edge else (unit, unit), True)
    witness[0] = str(a+(b-a)*witness[0])
    scale = 10**8
    while scale*tolerance < 100:
        scale *= 10
    result = []
    for p in range(1, k+1):
        low = max(Q(1), lo[p]/hi[0])
        high = hi[p]/lo[0]
        if low != high or max(low.numerator, low.denominator).bit_length() > 4096:
            low, high = Q(floor(scale*low), scale), Q(ceil(scale*high), scale)
        require(1 <= low <= high <= (1+tolerance)*low, "internal bound failure")
        result.append([str(low), str(high)])
    return {"version": "regroup-1", "input": digest(data), "relative": str(tolerance),
            "trees": ["".join(t) for t in trees], "witnesses": witness,
            "squared_costs": result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case")
    parser.add_argument("output")
    parser.add_argument("--relative", type=rational, default=Q(1, 10000))
    parser.add_argument("--limit", type=int, default=30000)
    args = parser.parse_args()
    proof = solve(read(args.case), args.relative, args.limit)
    with Path(args.output).open("x", encoding="utf-8") as f:
        json.dump(proof, f, sort_keys=True, separators=(",", ":"))
        f.write("\n")


if __name__ == "__main__":
    main()
