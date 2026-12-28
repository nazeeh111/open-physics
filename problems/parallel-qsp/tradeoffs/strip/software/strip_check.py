"""Independent reader for indexed root allocations in the closed vertical strip.

By the endpoint theorem every squared norm is a maximum of two products.
A certificate is always checked against a separately supplied problem.
"""

import json
from argparse import ArgumentParser
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import factorial, prod
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def dump(value):
    return json.dumps(value, sort_keys=True, allow_nan=False, separators=(",", ":")) + "\n"


def load(file):
    def unique(items):
        result = dict(items)
        require(len(result) == len(items), "duplicate key")
        return result

    return json.loads(Path(file).read_text(), object_pairs_hook=unique)


def number(v):
    require(type(v) in (int, str), "rational must be integer or string")
    return Q(v)


def read(data):
    require(type(data) is dict and set(data) == {"k", "q", "roots"}, "wrong problem keys")
    k, q = data["k"], data["q"]
    require(type(k) is int and type(q) is int and k >= 2 and q >= 1, "need k>=2, q>=1")
    require(type(data["roots"]) is list and len(data["roots"]) == k * q, "wrong length")
    a, b = [], []
    for root in data["roots"]:
        require(type(root) is list and len(root) == 2, "expected coordinate pair")
        x, y = map(number, root)
        require(2 * x * x <= 1, "outside the vertical strip")
        a.append((1 + x) ** 2 + y**2)
        b.append((1 - x) ** 2 + y**2)
    return k, q, a, b


def oracle(q, low, high):
    """Verify the optimum by removing the largest label first."""
    n = len(low)
    require(n <= 15, "proof of optimality requires at most 15 labels")

    @lru_cache(None)
    def price(group):
        return max(prod(values[i] for i in group) for values in (low, high))

    @lru_cache(None)
    def best(mask):
        if mask == 0:
            return Q(1)
        anchor = mask.bit_length() - 1
        free = [i for i in range(anchor) if mask >> i & 1]
        return min(
            price(row + (anchor,)) * best(mask - (1 << anchor) - sum(1 << i for i in row))
            for row in combinations(free, q - 1)
        )

    return best((1 << n) - 1) / max(prod(low), prod(high))


def check_rule(name, rows, low, high):
    k = len(rows)
    q = len(rows[0])
    den, num = (low, high) if prod(high) >= prod(low) else (high, low)
    prices = [num[i] / den[i] for i in range(k * q)]
    ids = sorted(range(k * q), key=prices.__getitem__, reverse=True)
    if name == "block":
        require([i for row in rows for i in row] == ids, name)
        return
    if name in {"exchange", "search"}:
        return
    loads = [Q(1)] * k
    for b in range(q):
        want = ids[b * k : (b + 1) * k]
        got = [r[b] for r in rows]
        if name == "mirror":
            if (q % 2 == 0 and 2 * b >= q) or (q % 2 and 2 * b != q - 1):
                got.reverse()
        elif name == "reverse_load":
            got = [got[j] for j in sorted(range(k), key=loads.__getitem__)]
        else:
            require(name == "stride", "unknown rule")
        require(want == got, "allocation inconsistent with " + name)
        for j, row in enumerate(rows):
            loads[j] *= prices[row[b]]


def verify(problem, record, require_search=False):
    k, q, a, b = read(problem)
    n = k * q
    require(type(record) is dict, "missing record")
    searched = "partitions" in record
    keys = {"problem", "choice", "allocations"}
    if searched:
        keys.add("partitions")
    require(set(record) == keys and dump(problem) == dump(record["problem"]), "wrong target")
    options = record["allocations"]
    main = {"block", "stride", "mirror", "reverse_load"}
    require(
        type(options) is dict and main <= set(options) <= main | {"exchange", "search"},
        "candidate keys",
    )
    require(
        ("search" in options) == searched and (searched or not require_search),
        "missing exhaustive proof",
    )
    denominator = max(prod(a), prod(b))
    costs = {}
    for name, data in options.items():
        require(type(data) is dict and set(data) == {"rows", "squared"}, "wrong row keys")
        rows = data["rows"]
        require(
            type(rows) is list
            and len(rows) == k
            and all(type(r) is list and len(r) == q for r in rows),
            "bad row lengths",
        )
        indices = [i for r in rows for i in r]
        require(
            all(type(i) is int for i in indices) and sorted(indices) == list(range(n)),
            "root identity",
        )
        numerator = prod(max(prod(seq[i] for i in row) for seq in (a, b)) for row in rows)
        costs[name] = numerator / denominator
        require(data["squared"] == str(costs[name]), "wrong ratio")
        check_rule(name, rows, a, b)
    require(
        record["choice"] == min(costs, key=lambda name: (costs[name], name)),
        "not best reported",
    )
    optimum = min(costs.values())
    if searched:
        require(
            n <= 15
            and type(record["partitions"]) is int
            and record["partitions"] == factorial(n) // factorial(k) // factorial(q) ** k,
            "partition count",
        )
        require(oracle(q, a, b) == optimum == costs["search"], "false optimum")
    return optimum


def decimal(x, mode):
    with localcontext() as ctx:
        ctx.prec = 12
        ctx.rounding = mode
        return str(Decimal(x.numerator) / Decimal(x.denominator))


def ratio_text(record):
    result = Q(record["allocations"][record["choice"]]["squared"])
    lo = decimal(result, ROUND_FLOOR)
    hi = decimal(result, ROUND_CEILING)
    return f"{record['choice']} squared cost in [{lo}, {hi}]. " + (
        "Optimal by exhaustive search."
        if "partitions" in record
        else "Optimal at the universal lower bound."
        if result == 1
        else "Optimal by opposite pairing."
        if record["problem"]["q"] == 2
        else "Upper bound only."
    )


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("certificate", type=Path)
    ap.add_argument("--require-search", action="store_true")
    args = ap.parse_args()
    record = load(args.certificate)
    verify(load(args.input), record, args.require_search)
    print(ratio_text(record))


if __name__ == "__main__":
    main()
