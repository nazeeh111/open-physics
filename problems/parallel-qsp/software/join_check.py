#!/usr/bin/env python3
"""Replay a two-bin global cut list independently, by sorted half-products."""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
from pathlib import Path

from verify import certify_layers, check, coefficients, exact_text, integer, read, require, signature


def families(n):
    """Fix object zero in the first bin for even n. Otherwise use the smaller bin."""
    m = n//2
    left, right = tuple(range(m)), tuple(range(m, n))
    for a in range(m+1):
        row = [s for s in combinations(left, a) if n % 2 or 0 in s]
        col = list(combinations(right, m-a))
        if row and col:
            yield left, right, row, col


def replay(z, points, target, scale, bins, even):
    """Report whether every survivor has the same objective as the incumbent."""
    n = len(z)
    key = signature(bins, z, even)
    total = remaining = tested = 0
    matched = True
    for left, right, rows, columns in families(n):
        total += len(rows)*len(columns)
        candidates = {a: (1 << len(columns))-1 for a in rows}
        for x, y in points:
            if not candidates:
                break

            def partial(indices, group):
                return prod(x[i] if i in group else y[i] for i in indices)
            # A reverse sweep. Process left products in increasing order,
            # deleting large right products as the bar for pruning drops.
            a = sorted((partial(left, s)*scale, s) for s in candidates)
            b = sorted((partial(right, s), i) for i, s in enumerate(columns))
            mask = (1 << len(b))-1
            for value, s in a:
                while b and value*b[-1][0] >= target:
                    mask ^= 1 << b.pop()[1]
                candidates[s] &= mask
                if not candidates[s]:
                    del candidates[s]
        remaining += sum(m.bit_count() for m in candidates.values())
        if matched:
            for s, mask in candidates.items():
                while mask:
                    bit = mask & -mask
                    u = s+columns[bit.bit_length()-1]
                    v = tuple(i for i in range(n) if i not in u)
                    tested += 1
                    if signature((u, v), z, even) != key:
                        matched = False
                        break
                    mask -= bit
                if not matched:
                    break
    require(total == comb(n, n//2)//(1 if n % 2 else 2), "wrong partition count")
    return matched, remaining, tested


def verify(doc, expected, complete=False, winner=False):
    require(doc["format"] == "pqsp-join-1", "unknown certificate format")
    core = doc["core"]
    require(type(doc["relax"]) is bool, "bad producer mode")
    report = check(core, expected, 2)
    job = core["job"]
    require(not job["actions"] and "pool" not in job and "cover" not in job,
            "unexpected embedded search")
    r = coefficients(expected)
    B, z = certify_layers(r, core["roots"])
    n = len(z)
    require(n >= 2, "need at least two root occurrences")
    S = 1 << (job["accuracy"]+4*n+20)
    target = prod(w[1] for w in job["best"]["norms"])*B**(2*n)
    exact_scale = S**2
    gap = 1 << job["gap"]
    cache = {}

    def probes(t):
        require(abs(integer(t)) <= B, "cut outside the interval")
        if t not in cache:
            cache[t] = tuple(max(0, abs(t-x)-4)**2+max(0, y-4)**2 for x, y in z)
        return cache[t]
    require(type(doc["points"]) is list, "expected a list of probe pairs")
    points = [(probes(x), probes(y)) for x, y in doc["points"]]
    even = not any(r[1::2])
    info = dict(cuts=len(points), partitions=comb(n, n//2)//(1 if n % 2 else 2),
                strict_survivors=None, relaxed_survivors=None)
    if report["common_maximum"]:
        report.update(status="universal", frontier=0)
    if not report["winner_proved"]:
        ok, size, _ = replay(z, points, target, exact_scale, job["best"]["bins"], even)
        info["strict_survivors"] = size
        if ok:
            report.update(status="joined", winner_proved=True,
                          optimal_squared=report["achieved_squared"], frontier=0)
        elif report["status"] == "partial" and points:
            ok, size, _ = replay(z, points, target*gap, exact_scale*(gap+1),
                                 job["best"]["bins"], even)
            info["relaxed_survivors"] = size
            if ok:
                top = prod(w[1] for w in job["best"]["norms"])
                # A survivor has the actual incumbent value, which can
                # be below the relaxed cutoff when its enclosure is loose.
                cutoff = Q(gap*top, (gap+1)*job["whole"][1]*S)
                lo = min(cutoff, report["achieved_squared"][0])
                report.update(status="joined", frontier=0,
                              optimal_squared=(max(Q(1), lo), report["achieved_squared"][1]))
    lo, hi = report["optimal_squared"]
    require(1 <= lo <= hi, "inconsistent optimal interval")
    require(not complete or report["status"] != "partial", "unresolved partitions")
    require(not winner or report["winner_proved"], "exact winner not established")
    return {**report, **info}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("proof", type=Path)
    p.add_argument("--input", type=Path, required=True)
    p.add_argument("--complete", action="store_true")
    p.add_argument("--winner", action="store_true")
    p.add_argument("--large", action="store_true",
                   help="allow D > 30 (exponential memory and work)")
    a = p.parse_args()
    poly = read(a.input)
    if not a.large and len(poly) > 61:
        p.error("above D=30 the pair table can be large. Pass --large to check anyway")
    result = verify(read(a.proof), poly, a.complete, a.winner)
    for tag in ("status", "winner_proved", "cuts", "partitions",
                "strict_survivors", "relaxed_survivors"):
        print(tag, result[tag])
    print("optimal_squared", *map(exact_text, result["optimal_squared"]))


if __name__ == "__main__":
    main()
