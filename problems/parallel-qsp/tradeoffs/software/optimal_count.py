"""Count every optimal partition using strict cover proofs and endpoint tests.

The count forgets bin order, conjugate representatives and scalar choices.
A disagreement between the two integer counts is an unresolved result.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod, factorial, comb
from pathlib import Path

import check
import cover_check
from check import insist, load, root_list, evaluate
from report import as_csv
from cover_study import cases, spec, HOME


def count(n, q, rows, limit=2_000_000):
    """Numbers of unordered exact covers, always branching on a fixed object."""
    candidates = [[] for _ in range(n)]
    data = set()
    for row in rows:
        mask = sum(1 << i for i in row)
        insist(0 <= mask < 1 << n and mask.bit_count() == q and mask not in data, "row labels")
        data.add(mask)
        for i in row:
            candidates[i].append(mask)
    order = sorted(range(n), key=lambda i: (len(candidates[i]), i))
    if len(data) == comb(n, q):
        return factorial(n) // (factorial(q) ** (n // q) * factorial(n // q))

    @lru_cache(maxsize=None)
    def rec(mask):
        if not mask:
            return 1
        if rec.cache_info().misses > limit:
            raise ValueError("tie count budget reached")
        i = next(i for i in order if (mask >> i) & 1)
        return sum(rec(mask ^ b) for b in candidates[i] if b & mask == b)

    return rec((1 << n) - 1)


def classify(pts, row, e, idx):
    if idx is not None and len(row) % 2 and len({idx[i] for i in row}) == 1:
        # A level of T_q. At level zero the two endpoints tie.
        return e * (2 * idx[row[0]] + 1 - len(pts) // len(row)) <= 0
    if cover_check.endpoint(pts, row) == e:
        return True
    p, err = check.center_data(pts, row)
    ref = evaluate(p, e)
    if max(evaluate(p, -e), p[0]) > ref + 2 * err:
        return False
    # Seek an exact dyadic counterexample. The numerical quality of the
    # witness affects the result only if it leaves an ambiguity.
    from poly import norm

    x = norm(p, 36)[2]
    if abs(x) <= 1 and evaluate(p, x) > ref + 2 * err:
        return False
    return None


def counts(inp, proof, limit=2_000_000):
    result = cover_check.verify(inp, proof)
    price = [Q(a, proof["grid"] ** 2) for a in proof["prices"]]
    strict = result["dual"] * proof["threshold"] / proof["scale"]
    insist(proof["exclude_selected"] and strict > result["upper"], "strict separation required")
    direct = proof["direct"]
    k, q, s = check.target(inp)
    insist(result["response"] == "target", "exact target")
    pts = root_list(s, direct["roots"])
    n = len(pts)
    insist(
        n == k * q
        and all(
            (a - x) ** 2 + (b - y) ** 2 > (r + t) ** 2
            for (a, b, r), (x, y, t) in combinations(pts, 2)
        ),
        "simple objects",
    )
    refs = cover_check.references(direct, q, pts)
    insist(len(refs) == 1, "requires a single reference partition into classes")
    idx = cover_check.composed(direct, pts, q)
    main = direct["bins"][direct["choice"]]
    forced, pieces, uncertain = 0, [], 0
    for block in sorted(refs[0]):
        labels = [i for i in range(n) if (block >> i) & 1]
        if len(labels) == q:
            forced += 1
            continue
        inc = [row for row in main if row[0] in labels]
        insist(
            len(inc) * q == len(labels) and all(i in labels for row in inc for i in row),
            "class labels",
        )
        side = next(e for e in (-1, 1) if all(classify(pts, row, e, idx) for row in inc))
        possible, certified = [], []
        bounds = {}
        for i in labels:
            a, b, r = pts[i]
            bounds[i] = tuple(
                (max(0, abs(a - side) + x) ** 2 + max(0, b + x) ** 2) / price[i] for x in (-r, r)
            )
        for local in combinations(range(len(labels)), q):
            row = tuple(labels[i] for i in local)
            if prod(bounds[i][1] for i in row) < 1:
                continue
            if prod(bounds[i][0] for i in row) * result["dual"] > result["upper"]:
                continue
            test = classify(pts, row, side, idx)
            if test is not False:
                possible.append(local)
            if test is True:
                certified.append(local)
        uncertain += len(possible) - len(certified)
        lo = count(len(labels), q, certified, limit)
        hi = count(len(labels), q, possible, limit) if len(possible) > len(certified) else lo
        pieces.append((side, len(labels), lo, hi))
    return (forced, pieces, uncertain, prod(t[2] for t in pieces), prod(t[3] for t in pieces))


def main():
    import json

    p = ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=HOME)
    p.add_argument("--input", type=Path)
    p.add_argument("--proof", type=Path)
    p.add_argument("--limit", type=int, default=2_000_000, help="memo states per class")
    p.add_argument("--case", action="append", choices=list(cases()))
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    if args.input or args.proof:
        insist(args.input and args.proof and not args.case and not args.write, "use both paths")
        fixed, parts, unresolved, low, high = counts(load(args.input), load(args.proof), args.limit)
        print("frozen", fixed, "classes", parts, "ambiguous rows", unresolved, "bounds", low, high)
        insist(1 <= low == high, "incomplete count")
        return
    insist(not args.case or not args.write, "partial table")
    out = []
    for name in args.case or cases():
        folder = args.root / name
        inp = load(folder / "input.json")
        insist(inp == json.loads(json.dumps(spec(name), default=str)), "target")
        fixed, parts, unresolved, low, high = counts(inp, load(folder / "proof.json"), args.limit)
        print(
            name,
            "frozen",
            fixed,
            parts,
            "ambiguous rows",
            unresolved,
            "bounds",
            low,
            high,
            flush=True,
        )
        out.append(
            dict(
                case=name,
                frozen=fixed,
                plus=prod(t[2] for t in parts if t[0] == 1),
                minus=prod(t[2] for t in parts if t[0] == -1),
                ambiguous_rows=unresolved,
                optimal_partitions=low,
            )
        )
        insist(1 <= low == high, "incomplete count")
    if not args.case:
        path = args.root / "ties.csv"
        table = as_csv(out)
        if args.write:
            path.write_text(table)
        insist(path.read_bytes() == table.encode(), "tie table mismatch")


if __name__ == "__main__":
    main()
