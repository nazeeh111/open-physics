"""Construct checked allocations for up to three complex root locations."""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

from extrema import bound, enclosure, load, natural, require, save
from three_check import instance, verify


def solve(inp, bits=40, search=False):
    k, q, z, m = instance(inp)
    require(natural(bits, 1) <= 256, "precision")
    if search:
        require(k * q <= 100 and k <= 12, "use the cyclic options at larger sizes")

    def cycles(start):
        rows = []
        for j in range(k):
            a = (m[1] + k - 1 - j) // k
            b = (m[2] + k - 1 - (j - start) % k) // k
            rows.append([q - a - b, a, b])
        return rows

    options = {"continue": cycles(m[1])}
    restart = cycles(0)
    if min(row[0] for row in restart) >= 0:
        options["restart"] = restart
    # Real-projection stride and consecutive blocks, without expanding the sites.
    stride = [[0] * 3 for _ in range(k)]
    blocked = [[0] * 3 for _ in range(k)]
    a = 0
    for t in sorted(range(3), key=z.__getitem__):
        b = a + m[t]
        for j in range(k):
            stride[j][t] = (b + k - 1 - j) // k - (a + k - 1 - j) // k
            blocked[j][t] = max(0, min(b, (j + 1) * q) - max(a, j * q))
        a = b
    options.update(stride=stride, block=blocked)
    prescribed = "continue" if q < 12 or (z[1][0] >= 0) == (z[2][0] >= 0) else "restart"
    depth = bits + (k * q).bit_length() + 12
    while depth <= 1024:
        price = lru_cache(None)(lambda u, depth=depth: bound(z, u, depth))

        def value(rows, price=price):
            vals = [price(tuple(r)) for r in rows]
            return tuple(prod(v[s] for v in vals) for s in (0, 1))

        den = price(m)

        def cost(pair, den=den):
            return enclosure((max(Q(1), pair[0] / den[1]), pair[1] / den[0]), bits)

        if den[0] == 0:
            depth *= 2
            continue
        proof = dict(
            format="three-sites-1", input=inp, bits=bits, depth=depth, prescription=prescribed
        )
        if search:
            kinds = [
                (a, b, q - a - b)
                for a in range(min(q, m[0]) + 1)
                for b in range(max(0, q - a - m[2]), min(q - a, m[1]) + 1)
            ]

            @lru_cache(None)
            def best(total, start, kinds=kinds, price=price):
                if not any(total):
                    return 1, Q(1), Q(1), ()
                ways = 0
                low = high = winner = None
                for j in range(start, len(kinds)):
                    row = kinds[j]
                    if any(x > y for x, y in zip(row, total)):
                        continue
                    n, l, h, r = best(tuple(y - x for x, y in zip(row, total)), j)
                    if not n:
                        continue
                    pl, ph = price(row)
                    ways += n
                    if low is None or pl * l < low:
                        low = pl * l
                    if high is None or ph * h < high:
                        high = ph * h
                        winner = (row,) + r
                return ways, low, high, winner

            ways, l, h, winner = best(m, 0)
            proof.update(tables=ways, optimum=cost((l, h)))
            options["search"] = list(map(list, winner))
        costs = {j: cost(value(rows)) for j, rows in options.items()}
        if all((v[1] - v[0]) * (1 << bits) <= 4 * v[0] for v in costs.values()):
            proof.update(
                choice=min(costs, key=lambda j: (costs[j][1], j)),
                allocations={
                    j: dict(rows=rows, squared=costs[j]) for j, rows in options.items()
                },
            )
            verify(inp, proof, search)
            return proof
        depth *= 2
    raise ArithmeticError("norm enclosure needs more precision")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input")
    ap.add_argument("certificate")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--bits", type=int, default=40)
    a = ap.parse_args()
    target = load(a.input)
    result = solve(target, a.bits, a.search)
    save(a.certificate, result)
    print(json.dumps(verify(target, load(a.certificate), a.search), indent=2))
