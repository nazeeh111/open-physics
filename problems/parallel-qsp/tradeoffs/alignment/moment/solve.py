"""Select one packet by successively releasing polynomial moment constraints."""
import argparse
from fractions import Fraction as F
from math import gcd, lcm
from pathlib import Path

from verify import encode, parse, read, require


def signatures(sites):
    rows = []
    for a, b, _ in sites:
        u, v = a*a+b*b, (1-a)**2+b*b
        m = max(u, v)
        rows.append((1-u/m, 1-v/m, 1/m))
    return rows


def reserve(sites, coeff, B):
    """First indices at a site realize the union, even when cells overlap."""
    n = len(sites)
    saved = [0]*n
    for j in range(8):
        need = B
        for i, (a, _, count) in enumerate(sites):
            x = max(F(j, 8), min(a, F(j+1, 8)))
            l, r, c = coeff[i]
            if l*(1-x)+r*x+c*x*(1-x) > F(3, 4):
                take = min(need, count)
                saved[i] = max(saved[i], take)
                need -= take
                if not need:
                    break
    guard = [0]*n
    for axis in range(3):
        need = 56
        for i in sorted(range(n), key=lambda i: -coeff[i][axis]):
            take = min(need, sites[i][2]-saved[i])
            guard[i] = max(guard[i], take)
            need -= take
            if not need:
                break
    return saved, guard


def column(triple, order):
    """Return a positive integral multiple of one rational constraint column."""
    a, b, c = triple
    scale = lcm(a.denominator, b.denominator, c.denominator)
    y = [int(t*scale) for t in (a, b-a+c, -c)]
    coeff = [1]
    terms = [scale**order]
    for t in range(1, order+1):
        block = [0]*(len(coeff)+2)
        for j, z in enumerate(coeff):
            for i in range(3):
                block[j+i] += z*y[i]
        coeff = block
        terms += [z*scale**(order-t) for z in coeff]
    return terms


def null(columns):
    """Eliminate on integer columns, carrying a dependence on the input."""
    width = len(columns)
    height = len(columns[0])
    basis = []
    for j, col in enumerate(columns):
        v = col+[int(i == j) for i in range(width)]
        for row, b in basis:
            if v[row]:
                p, t = b[row], v[row]
                v = [p*x-t*y for x, y in zip(v, b)]
                g = gcd(*v)
                v = [x//g for x in v]
        if not any(v[:height]):
            raw = [a*z[0] for a, z in zip(v[height:], columns)]
            g = gcd(*raw)
            step = [a//g for a in raw]
            require(sum(step) == 0 and min(step) < 0 < max(step), "invalid direction")
            return step
        basis.append((next(i for i in range(height) if v[i]), v))
    raise ArithmeticError("more columns than rows required")


def select(coeff, remaining, target, d):
    mass = sum(remaining)
    fixed = [c*target//mass for c in remaining]
    votes = [c*target % mass for c in remaining]
    denominator = mass
    steps = []
    for t in range(d, -1, -1):
        capacity = (t+1)**2
        while True:
            live = [j for j, v in enumerate(votes) if 0 < v < denominator]
            if len(live) <= capacity:
                break
            indices = live[:capacity+1]
            direction = null([column(coeff[i], t) for i in indices])
            limit = min(F(denominator-votes[i] if x > 0 else votes[i], abs(x))
                        for i, x in zip(indices, direction) if x)
            p, q = limit.as_integer_ratio()
            denominator *= q
            votes = [v*q for v in votes]
            for i, x in zip(indices, direction):
                votes[i] += p*x
            g = gcd(denominator, *votes)
            denominator //= g
            votes = [x//g for x in votes]
            # One denominator per move. Hex removes decimal conversion limits.
            steps.append([t, hex(denominator), [hex(v) for v in votes]])
    require(all(v in (0, denominator) for v in votes), "last fractional occurrence")
    return [f+v//denominator for f, v in zip(fixed, votes)], steps


def build(data):
    k, n, q, B, sites, _ = parse(data)
    counts = [row[2] for row in sites]
    A = G = [0]*len(counts)
    steps = []
    if q > 8*B+168:
        info = signatures(sites)
        A, G = reserve(sites, info, B)
        rest = [c-a-g for c, a, g in zip(counts, A, G)]
        d = 1
        while 3**d*q > 4**d:
            d += 1
        selected, steps = select(info, rest, q-sum(A)-sum(G), d)
        first = [x+a+g for x, a, g in zip(selected, A, G)]
    else:
        first = []
        need = q
        for c in counts:
            first.append(min(c, need))
            need -= first[-1]
    # Deal the remaining occurrences cyclically in complete runs.
    rows = [first]+[[0]*len(first) for _ in range(k-1)]
    start = 0
    for i, c in enumerate(counts):
        whole, extra = divmod(c-first[i], k-1)
        for j in range(k-1):
            rows[1+(start+j) % (k-1)][i] = whole+int(j < extra)
        start = (start+extra) % (k-1)
    return {"version": "moments-1", "A": A, "G": G, "moves": steps, "rows": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("output")
    args = parser.parse_args()
    obj = build(read(args.input))
    with Path(args.output).open("x", encoding="utf-8") as stream:
        stream.write(encode(obj)+"\n")


if __name__ == "__main__":
    main()
