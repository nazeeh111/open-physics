"""Produce or recheck a cost certificate on a rational root inventory.

The structural tests need only the roots. Optional comparisons keep the
current result unless an exact price or disjoint bounds prove an improvement.
"""

import argparse
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
import sys

from certify import certify, wins
from endpoint import allocate
from packet_io import digest, encode, problem, read, require
from confirm import (MAX_EXPAND, MAX_SMALL, SCHEME, check, endpoint_value,
                     expand, fraction_text, sizes, test_weights)


class Exhausted(Exception):
    """The optional exact search ran out of transitions."""


def subsets(items, loads, quota):
    """Generate the minimum and a sparse certificate of Bellman lower bounds."""
    bounds = {}
    available = quota

    @lru_cache(None)
    def cost(mask):
        return max(1, prod((r for i, r in enumerate(items) if mask & (1 << i)), start=Q(1)))

    @lru_cache(None)
    def visit(mask, depth):
        nonlocal available
        if depth+1 == len(loads):
            return cost(mask), (mask,)
        live = [i for i in range(len(items)) if mask & (1 << i)]
        fixed = ()
        if loads[depth] == loads[-1]:
            fixed = (live.pop(0),)
        best = None
        for choice in combinations(live, loads[depth]-len(fixed)):
            if available <= 0:
                raise Exhausted
            available -= 1
            row = sum(1 << i for i in fixed+choice)
            rest = mask ^ row
            here = cost(row)
            if best is not None and here*cost(rest) >= best[0]:
                continue
            after, tail = visit(rest, depth+1)
            price = here*after
            if best is None or price < best[0]:
                best = price, (row,)+tail
                if price == cost(mask):
                    break
        if best[0] > cost(mask):
            bounds[mask] = best[0]
        return best

    _, parts = visit((1 << len(items))-1, 0)
    rows = [[i for i in range(len(items)) if mask & (1 << i)] for mask in parts]
    return rows, [[m, fraction_text(x)] for m, x in sorted(bounds.items())]


def pack(groups, sites):
    """Convert indexed occurrences back to site counts."""
    labels = [i for i, (_, _, count) in enumerate(sites) for _ in range(count)]
    rows = [[0]*len(sites) for _ in groups]
    for row, members in zip(rows, groups, strict=True):
        for i in members:
            row[labels[i]] += 1
    return rows


def by_endpoint(sites, loads, ratios, initial, budget):
    items = expand(sites, ratios)
    k, n = len(loads), len(items)
    best, denominator = endpoint_value(initial, ratios)
    answer, label, lower = initial, "endpoint", []

    def record():
        tag = "unit" if best == denominator else label
        return tag, answer, {"squared": fraction_text(Q(best, denominator)),
                             "lower": [] if tag == "unit" else lower}

    if best == denominator or n == k:
        return record()
    reflect = prod(items) < 1
    values = [1/r for r in items] if reflect else items
    order = sorted(range(n), key=lambda i: -values[i])
    groups = [[] for _ in loads]
    score = [Q(1)]*k
    for i in range(0, n, k):
        eligible = [j for j in range(k) if len(groups[j]) < loads[j]]
        for j, idx in zip(sorted(eligible, key=score.__getitem__), order[i:i+k], strict=True):
            groups[j].append(idx)
            score[j] *= values[idx]
    alternate = pack(groups, sites)
    price, _ = endpoint_value(alternate, ratios)
    if price < best:
        best, answer = price, alternate
    if n == 2*k:
        label = "opposites"
    elif best != denominator and budget and n <= MAX_SMALL:
        try:
            optimum, proof = subsets(items, loads, budget)
        except Exhausted:
            return record()
        answer = pack(optimum, sites)
        best, _ = endpoint_value(answer, ratios)
        lower, label = proof, "residual"
    return record()


def central(k, n, sites):
    """Batch whole pairs, even at high multiplicity. Refuse any unmatched residue."""
    if n % (2*k):
        return None
    c = (min(a for a, _, _ in sites)+max(a for a, _, _ in sites))/2
    if not -1 < c < 1:
        return None
    pool = {}
    for i, (a, h, count) in enumerate(sites):
        if 2*((a-c)**2-h) < (1+abs(c))**2:
            return None
        pool.setdefault((a, h), []).append([i, count])
    rows, capacity = [[0]*len(sites) for _ in range(k)], n//(2*k)
    current, remaining = 0, capacity
    for (a, h), first in sorted(pool.items()):
        if a >= c:
            continue
        other = pool.get((2*c-a, h), [])
        while first and other:
            i, r = first[-1]
            j, s = other[-1]
            b = min(r, s, remaining)
            rows[current][i] += b
            rows[current][j] += b
            remaining -= b
            if remaining == 0:
                current += 1
                remaining = capacity
            for group in (first, other):
                group[-1][1] -= b
                if group[-1][1] == 0:
                    group.pop()
        if first or other:
            return None
    if any(pool.values()) or current != k:
        return None
    return rows


def intervals(data, baseline, info, bits, extra):
    plans = [certify(data, baseline, bits, cut=info["cut"])]
    selected = 0

    def consider(rows, opts):
        nonlocal selected
        if any(rows == p["rows"] for p in plans):
            return
        try:
            other = certify(data, rows, bits, **opts)
        except ValueError as exc:
            # Absence of a second enclosure never replaces the certified baseline.
            print("Alternative skipped:", exc, file=sys.stderr)
            return
        if wins(plans[selected], other):
            selected = len(plans)
        plans.append(other)

    if data["k"] == 2:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
        try:
            from paired import reassign
        finally:
            sys.path.pop(0)
        try:
            challenger = reassign(data, baseline)
        except ValueError:
            challenger = None
        if challenger is not None:
            consider(challenger, {"cut": -2})
    if extra:
        for variant in ({"fixed": True}, {"adaptive": True}):
            rows, meta = allocate(data, **variant)
            consider(rows, {"cut": meta["cut"]})
    return "interval", plans[selected]["rows"], dict(options=plans, selected=selected)


def solve(data, bits=24, budget=50000, extra=False):
    require(type(bits) is int and 4 <= bits <= 60, "bad log precision")
    require(type(budget) is int and budget >= 0, "invalid search budget")
    k, n, sites = problem(data)
    initial, info = allocate(data)
    centered = central(k, n, sites)
    if all(a >= 0 for a, _, _ in sites) or all(a <= 0 for a, _, _ in sites):
        method, rows, certificate = "common", initial, {}
    elif centered is not None:
        method, rows, certificate = "center", centered, {}
    elif n <= MAX_EXPAND and (ratios := test_weights(sites)) is not None:
        method, rows, certificate = by_endpoint(sites, sizes(k, n), ratios, initial, budget)
    else:
        method, rows, certificate = intervals(data, initial, info, bits, extra)
    result = {"version": SCHEME, "input": digest(data), "method": method,
              "rows": rows, "certificate": certificate}
    check(data, result)
    return result


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("case")
    args.add_argument("plan", type=Path)
    args.add_argument("--resume", action="store_true", help="recheck an existing result for this input")
    args.add_argument("--extra", action="store_true", help="also try two clipped assignments")
    args.add_argument("--bits", type=int, default=24, choices=range(4, 61), metavar="B")
    args.add_argument("--budget", type=int, default=50000,
                      help="maximum recursive transitions in the small endpoint solver")
    opt = args.parse_args()
    if opt.budget < 0:
        args.error("--budget must be nonnegative")
    if not opt.resume and opt.plan.exists():
        args.error("plan already exists, use --resume to check it or choose a fresh file")
    data = read(opt.case)
    if opt.resume and opt.plan.exists():
        plan = read(opt.plan)
        summary = check(data, plan)
        if plan["method"] == "interval":
            opts = plan["certificate"]["options"]
            require(all(entry["bits"] >= opt.bits for entry in opts), "insufficient saved precision")
        print("verified existing plan")
    else:
        plan = solve(data, opt.bits, opt.budget, opt.extra)
        summary = check(data, plan)
        payload = encode(plan)+"\n"
        with opt.plan.open("x", encoding="utf-8") as output:
            output.write(payload)
    print(encode(summary))


if __name__ == "__main__":
    main()
