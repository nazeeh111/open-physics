"""Certify exact factors when every root has squared real part at most 1/2.

The input is an indexed list of complex roots given by rational coordinates.
For each slot the output lists the original root indices, starting from zero.
Run with --search on small examples for an exhaustive optimality check.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path

from strip_check import dump, load, ratio_text, read, require, verify


def assignments(k, q, prices):
    n = k * q
    reflect = prod(prices) < 1
    weights = [1 / p if reflect else p for p in prices]
    order = sorted(range(n), key=lambda i: (-weights[i], i))

    def build(rule):
        rows = [[] for _ in range(k)]
        loads = [Q(1)] * k
        for b in range(q):
            indices = order[b * k : (b + 1) * k]
            slots = list(range(k))
            if rule == "reverse_load":
                slots.sort(key=loads.__getitem__)
            elif rule == "mirror":
                if (q % 2 and b != q // 2) or (not q % 2 and b >= q // 2):
                    slots.reverse()
            for i, j in zip(indices, slots, strict=True):
                rows[j].append(i)
                loads[j] *= weights[i]
        return rows

    return {
        "stride": build("stride"),
        "mirror": build("mirror"),
        "reverse_load": build("reverse_load"),
        "block": [order[j * q : (j + 1) * q] for j in range(k)],
    }


def improve(prices, groups, steps):
    """Use exact local improvements and stop on a tie."""
    rows = [r[:] for r in groups]
    for _ in range(steps):
        cost = [prod(prices[i] for i in row) for row in rows]
        best = Q(1)
        move = None
        for a, u in enumerate(cost):
            if u <= 1:
                continue
            for b, v in enumerate(cost):
                if v >= 1:
                    continue
                for i, r in enumerate(rows[a]):
                    for j, s in enumerate(rows[b]):
                        z = prices[r] / prices[s]
                        if z <= 1 or z >= u / v:
                            continue
                        ratio = max(1, u / z) * max(1, v * z) / u
                        if ratio < best:
                            best = ratio
                            move = a, b, i, j
        if move is None:
            return rows
        a, b, i, j = move
        rows[a][i], rows[b][j] = rows[b][j], rows[a][i]
    return rows


def search(q, prices):
    """Enumerate unordered sets of labeled rows. Cache the best suffix."""
    n = len(prices)
    require(n <= 15, "exact enumeration is limited to 15 roots")

    @lru_cache(None)
    def best(labels):
        if not labels:
            return Q(1), (), 1
        opt = None
        total = 0
        for others in combinations(labels[1:], q - 1):
            row = (labels[0],) + others
            rest = tuple(i for i in labels[1:] if i not in others)
            after, trees, count = best(rest)
            total += count
            value = max(Q(1), prod(prices[i] for i in row)) * after
            if opt is None or value < opt[0]:
                opt = value, (row,) + trees
        return opt[0], opt[1], total

    _, path, count = best(tuple(range(n)))
    return [list(s) for s in path], count


def solve(problem, exhaustive=False, swaps=0):
    k, q, left, right = read(problem)
    prices = [b / a for a, b in zip(left, right, strict=True)]
    upfront = max(Q(1), prod(prices))

    def outcome(rows):
        total = prod(max(Q(1), prod(prices[i] for i in r)) for r in rows)
        return total / upfront

    candidates = assignments(k, q, prices)

    def cheapest():
        return min(candidates, key=lambda tag: (outcome(candidates[tag]), tag))

    if swaps:
        require(0 < swaps <= 1000, "steps must be in 0..1000")
        candidates["exchange"] = improve(prices, candidates[cheapest()], swaps)
    record = {"problem": problem}
    if exhaustive:
        candidates["search"], record["partitions"] = search(q, prices)
    winner = cheapest()
    record.update(
        choice=winner,
        allocations={
            tag: {"rows": rows, "squared": str(outcome(rows))}
            for tag, rows in candidates.items()
        },
    )
    verify(problem, record, exhaustive)
    return record


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--search", action="store_true")
    ap.add_argument(
        "--swaps", type=int, default=0, help="maximum number of improving pair exchanges"
    )
    args = ap.parse_args()
    record = solve(load(args.input), args.search, args.swaps)
    with args.output.open("x") as f:
        f.write(dump(record))
    print(ratio_text(record))


if __name__ == "__main__":
    main()
