"""Continuous norm and count-table checker for three-site allocations."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

from extrema import (
    bound,
    canonical,
    enclosure,
    load,
    natural,
    print_bounds,
    rational,
    require,
)


def instance(inp):
    require(type(inp) is dict and set(inp) == {"k", "q", "sites"}, "input fields")
    k, q = natural(inp["k"], 2), natural(inp["q"], 1)
    require(type(inp["sites"]) is list and 1 <= len(inp["sites"]) <= 3, "1 to 3 sites")
    pooled = {}
    for a, b, n in inp["sites"]:
        z = rational(a), abs(rational(b))
        pooled[z] = pooled.get(z, 0) + natural(n, 1)
    ordered = sorted(pooled.items(), key=lambda p: (-p[1], p[0]))
    ordered += [((Q(0), Q(0)), 0)] * (3 - len(ordered))
    z, m = zip(*ordered)
    require(sum(m) == k * q, "root count must equal k q")
    return k, q, z, m


def verify(inp, proof, exact=False):
    k, q, z, m = instance(inp)
    require(
        proof["format"] == "three-sites-1" and canonical(inp) == canonical(proof["input"]),
        "different target",
    )
    bits = natural(proof["bits"], 1)
    depth = natural(proof["depth"], 1)
    require(bits <= 256 and depth <= 1024, "verification precision")
    cache = lru_cache(None)(lambda u: bound(z, u, depth))
    den = cache(m)
    require(den[0] > 0, "denominator")

    def cost_interval(num):
        return enclosure((max(Q(1), num[0] / den[1]), num[1] / den[0]), bits)

    def witness(entry):
        rows = entry["rows"]
        require(type(rows) is list and len(rows) == k, "number of slots")
        for row in rows:
            require(len(row) == 3 and sum(map(natural, row)) == q, "degree")
        require(tuple(map(sum, zip(*rows))) == m, "column total")
        vals = [cache(tuple(row)) for row in rows]
        price = cost_interval([prod(t[i] for t in vals) for i in (0, 1)])
        require(canonical(entry["squared"]) == canonical(price), "continuous bound")
        return price

    opts = proof["allocations"]
    require(
        type(opts) is dict and {"continue", "stride", "block"} <= set(opts),
        "missing allocations",
    )
    require(
        set(opts) <= {"continue", "restart", "stride", "block", "search"},
        "unexpected candidate",
    )
    prices = {name: witness(v) for name, v in opts.items()}
    expected = {}
    for name in ("continue", "restart", "stride", "block"):
        rows = [[0] * 3 for _ in range(k)]
        if name in ("continue", "restart"):
            for t in (1, 2):
                origin = m[1] if t == 2 and name == "continue" else 0
                for i in range(k):
                    rows[(origin + i) % k][t] = m[t] // k + int(i < m[t] % k)
            for row in rows:
                row[0] = q - row[1] - row[2]
        else:
            start = 0
            for t in sorted(range(3), key=z.__getitem__):
                stop = start + m[t]
                for i in range(k):
                    if name == "stride":
                        # Indices in [start,stop) congruent to i mod k.
                        first = start + (i - start) % k
                        rows[i][t] = len(range(first, stop, k))
                    else:
                        rows[i][t] = max(0, min(stop, q * i + q) - max(start, q * i))
                start = stop
        if min(map(min, rows)) >= 0:
            expected[name] = rows
    require(
        {j: v["rows"] for j, v in opts.items() if j != "search"} == expected,
        "named assignments",
    )
    rule = "continue" if q < 12 or (z[1][0] >= 0) == (z[2][0] >= 0) else "restart"
    require(proof["prescription"] == rule, "three-site rule")
    require(proof["choice"] == min(prices, key=lambda i: (prices[i][1], i)), "ranking")
    answer = {
        "choice": proof["choice"],
        "prescription": rule,
        "squared": {j: print_bounds(v, bits) for j, v in prices.items()},
    }
    if "search" in opts or exact:
        require("search" in opts and k * q <= 100 and k <= 12, "small search required")

        # Rows are sorted to forget slot labels. Generate by the two smaller
        # columns, in a different order from the optimizer.
        @lru_cache(None)
        def visit(left, a, b, smallest):
            if left == 0:
                return int(a == b == 0), Q(1), Q(1)
            count = 0
            floors, ceilings = [], []
            for i in range(min(a, q) + 1):
                for j in range(min(b, q - i) + 1):
                    if (i, j) < smallest or a + b - i - j > (left - 1) * q:
                        continue
                    n, l, h = visit(left - 1, a - i, b - j, (i, j))
                    if n:
                        x, y = cache((q - i - j, i, j))
                        floors.append(l * x)
                        ceilings.append(h * y)
                        count += n
            return (count, min(floors), min(ceilings)) if count else (0, Q(0), Q(0))

        count, l, h = visit(k, m[1], m[2], (0, 0))
        opt = cost_interval((l, h))
        require(natural(proof["tables"], 1) == count, "count of feasible tables")
        require(
            canonical(opt) == canonical(proof["optimum"]) and prices["search"][1] == opt[1],
            "minimum over all count tables",
        )
        answer.update(tables=count, optimum=print_bounds(opt, bits))
    else:
        require("optimum" not in proof and "tables" not in proof, "unsupported optimum")
    return answer


if __name__ == "__main__":
    import json

    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input")
    ap.add_argument("certificate")
    ap.add_argument("--require-search", action="store_true")
    a = ap.parse_args()
    print(json.dumps(verify(load(a.input), load(a.certificate), a.require_search), indent=2))
