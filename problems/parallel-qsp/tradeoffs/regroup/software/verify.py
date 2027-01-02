"""Independent checker for fixed-packet regrouping, without importing solve.py."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, comb, lcm, prod

from packet_io import digest, problem, rational, read, require


def transform(m):
    """Matrix from powers to a common-denominator Bernstein row."""
    divisor = lcm(*(comb(m, i) for i in range(m+1)))
    return divisor, [[comb(j, i)*(divisor//comb(m, i)) for i in range(j+1)]
                     for j in range(m+1)]


def endpoints(row, left, width, factor, matrix, lift):
    """Rebuild from powers, in physical coordinates scaled by factor."""
    poly = [1]
    for x, h in row:
        u, v = left-x*factor, width
        c0, c1, c2 = u*u+h*factor*factor, 2*u*v, v*v
        out = [0]*(len(poly)+2)
        for i, val in enumerate(poly):
            out[i] += val*c0
            out[i+1] += val*c1
            out[i+2] += val*c2
        poly = out
    m = len(poly)-1
    coeff = [sum(v*poly[i] for i, v in enumerate(line)) for line in matrix]
    reverse = coeff[0] < coeff[-1]
    if reverse:
        coeff.reverse()
    a = max(coeff)
    require(a > 0, "a packet vanished identically")
    # A positive grid ratio b/lift certifies the geometric chord if every
    # Bernstein coefficient is below the affine line in the last check.
    b = max(-((-lift*j*a)//(j*a+m*(a-coeff[j]))) for j in range(1, m+1))
    require(0 < b <= lift and
            all(m*b*(a-c) >= j*a*(lift-b) for j, c in enumerate(coeff)),
            "invalid chord")
    return (a*b, a*lift) if reverse else (a*lift, a*b)


def dynamic(left, right):
    """One integer recurrence. No ratio sort or division by site values."""
    k = len(left)//2
    dp = [1]+[0]*k
    for i, (u, v) in enumerate(zip(left, right, strict=True)):
        for j in range(min(k, i+1), 0, -1):
            dp[j] = max(dp[j]*v, dp[j-1]*u)
        dp[0] *= v
    return dp[1:]


def cells(code, interval, size):
    require(type(code) is str and code, "bad tree")
    pending = [(((*interval, 1),)*size, 0)]
    for character in code:
        require(pending, "trailing tree symbols")
        box, depth = pending.pop()
        if character == ".":
            yield box
        else:
            require(character == "*" and depth < 180, "bad branch")
            axis = depth % size
            lo, hi, factor = box[axis]
            mid = lo+hi
            for side in [(mid, 2*hi, 2*factor), (2*lo, mid, 2*factor)]:
                pending.append((box[:axis]+(side,)+box[axis+1:], depth+1))
    require(not pending, "incomplete cover")


def verify(data, proof, requested=Q(1), inventory=None):
    l, r, rows = problem(data)
    d = len(rows)
    if inventory is not None:
        a, b, src = problem(inventory)
        require((a, b, len(src)) == (l, r, d) and
                sorted(t for seq in src for t in seq) == sorted(t for seq in rows for t in seq),
                "the packetization changed the inventory")
    k = d//2
    keys = {"version", "input", "relative", "trees", "witnesses", "squared_costs"}
    require(type(proof) is dict and set(proof) == keys, "bad certificate keys")
    require(proof["version"] == "regroup-1" and proof["input"] == digest(data),
            "wrong problem or scheme")
    tolerance = rational(proof["relative"])
    require(0 < tolerance <= requested <= 1, "unacceptable precision")
    for key, size in [("trees", 2), ("witnesses", k+1), ("squared_costs", k)]:
        require(type(proof[key]) is list and len(proof[key]) == size, "bad "+key)

    def site(s):
        t = rational(s)
        require(l <= t <= r, "point outside the interval")
        return t

    # Clear denominators globally. The resulting common packet scales cancel.
    scale = lcm(l.denominator, r.denominator,
                *(v.denominator for row in rows for pair in row for v in pair))
    native = [[(int(x*scale), int(h*scale**2)) for x, h in row] for row in rows]
    interval = int(l*scale), int(r*scale)
    m = 2*len(rows[0])
    denom, matrix = transform(m)
    lift = 1 << ceil(1024*d/tolerance).bit_length()

    @lru_cache(maxsize=4096)
    def points(x):
        u, v = (x*scale).as_integer_ratio()
        return (tuple(prod((u-v*a)**2+v*v*h for a, h in row) for row in native), v**m)

    def evaluate(x, y, chosen):
        (u, ud), (v, vd) = points(x), points(y)
        num = prod(u[i] if i in chosen else v[i] for i in range(d))
        return Q(num, ud**len(chosen)*vd**(d-len(chosen)))

    @lru_cache(maxsize=4096)
    def corner(cell):
        a, b, factor = cell
        pairs = [endpoints(row, a, b-a, factor, matrix, lift) for row in native]
        return tuple(zip(*pairs)), factor**m*denom*lift

    witnesses = proof["witnesses"]
    low = evaluate(l, site(witnesses[0]), set())
    require(low > 0, "zero normalizer witness")
    high = Q(0)
    for cell, in cells(proof["trees"][0], interval, 1):
        pair, den = corner(cell)
        high = max(high, Q(max(map(prod, pair)), den**d))
    require(low <= high, "bad normalizer")
    result = []
    for p in range(1, k+1):
        w = witnesses[p]
        require(type(w) is list and len(w) == 3, "bad witness")
        subset = w[2]
        require(type(subset) is list and len(subset) == p and
                all(type(i) is int and 0 <= i < d for i in subset) and
                sorted(set(subset)) == subset, "bad subset")
        lower = evaluate(site(w[0]), site(w[1]), set(subset))
        claim = proof["squared_costs"][p-1]
        require(type(claim) is list and len(claim) == 2, "missing bound")
        lo, hi = map(rational, claim)
        require(1 <= lo <= max(Q(1), lower/high) <= hi
                <= (1+tolerance)*lo, f"incorrect enclosure at p={p}")
        result.append((lo, hi))
    limits = [hi*low for _, hi in result]
    signs = [1 if max(x for x, _ in row) <= l else
             -1 if min(x for x, _ in row) >= r else 0 for row in rows]
    edge = 0 not in signs and abs(sum(signs)) <= 1
    for box in cells(proof["trees"][1], interval, 1 if edge else 2):
        pair_b, db = corner(box[-1])
        if edge:
            pair_a, da = (points(l)[0], points(r)[0]), 1
        else:
            pair_a, da = corner(box[0])
        budgets = [int(limit*(da**p*db**(d-p))) for p, limit in enumerate(limits, 1)]
        for u, v in product(pair_a, pair_b):
            require(all(num <= cap for num, cap in zip(dynamic(u, v), budgets, strict=True)),
                    "uncertified numerator")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case")
    parser.add_argument("certificate")
    parser.add_argument("--relative", type=rational, default=Q(1))
    parser.add_argument("--inventory", help="also check a source layout")
    args = parser.parse_args()
    original = read(args.inventory) if args.inventory else None
    result = verify(read(args.case), read(args.certificate), args.relative, original)
    print("p  squared_cost_lower  squared_cost_upper")
    for p, (lo, hi) in enumerate(result, 1):
        print(p, lo, hi)


if __name__ == "__main__":
    main()
