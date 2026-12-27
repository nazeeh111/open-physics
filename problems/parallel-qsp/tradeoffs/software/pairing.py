"""Bipartite assignment algorithm for optimal degree-two factorization.

The Hungarian algorithm runs directly on positive rational ratios. The
certificate's lower bound is verified in pair_check.py without running
the optimization or assuming correct endpoint classification.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
import check
from check import insist, load, rational
from direct import compile_factors, block, key
from poly import norm, save
from roots import isolate, unpack
import pair_check


def hungarian(weight):
    """Minimum product permutation. Return primal columns and dual prices."""
    n = len(weight)
    insist(all(len(row) == n and min(row) > 0 for row in weight), "positive square matrix")
    if not n:
        return [], [], []
    u = [min(row) for row in weight]
    v = [Q(1)]*n
    # R is the matching indexed by columns. Column n is the starting vertex.
    R = [None]*(n+1)
    for start in range(n):
        R[n] = start
        slack, previous, visited = [None]*n, [None]*n, set()
        j = n
        while True:
            visited.add(j)
            i = R[j]
            for h in range(n):
                if h not in visited:
                    change = weight[i][h]/(u[i]*v[h])
                    if slack[h] is None or change < slack[h]:
                        slack[h], previous[h] = change, j
            scale, j = min((slack[h], h) for h in range(n) if h not in visited)
            insist(scale >= 1, "dual feasibility")
            for h in visited:
                u[R[h]] *= scale
                if h != n:
                    v[h] /= scale
            for h in range(n):
                if h not in visited:
                    slack[h] /= scale
            if R[j] is None:
                break
        while j != n:
            R[j] = R[previous[j]]
            j = previous[j]
    permutation = [None]*n
    for j, i in enumerate(R[:-1]):
        permutation[i] = j
        insist(weight[i][j] == u[i]*v[j], "assignment equality")
    a = max(u)
    u, v = [x/a for x in u], [x*a for x in v]
    insist(all(u[i]*v[j] <= weight[i][j] for i in range(n) for j in range(n)), "dual check")
    return permutation, u, v


def plan(points, bits):
    n = len(points)
    anchors = [-1 if x > 0 else 1 for x, _, _ in points]
    base = [pair_check.floor_at(p, x) for p, x in zip(points, anchors)]
    insist(all(x > 0 for x in base), "refine root boxes")
    a, b = [[i for i in range(n) if anchors[i] == side] for side in (-1, 1)]
    tests, weights = [], {}
    for i, j in combinations(range(n), 2):
        x, y, _ = points[i]
        u, v, _ = points[j]
        if anchors[i] == anchors[j]:
            t = Q(anchors[i])
        else:
            if y == v == 0:
                candidates = [Q(-1), Q(1), max(Q(-1), min(Q(1), (x+u)/2))]
            else:
                _, _, (loc, _) = block(points, (i, j), bits)
                candidates = [Q(-1), Q(1), Q(loc)]
            def value(s):
                return pair_check.floor_at(points[i], s)*pair_check.floor_at(points[j], s)
            t = max(candidates, key=value)
            weights[i, j] = weights[j, i] = min(Q(1), value(t)/(base[i]*base[j]))
        tests.append(t)
    size = max(len(a), len(b))
    table = [[weights[a[i], b[j]] if i < len(a) and j < len(b) else Q(1)
              for j in range(size)] for i in range(size)]
    order, left, right = hungarian(table)
    insist(all(p <= 1 for p in left+right), "dummy prices")
    groups, remaining = [], []
    prices = list(base)
    for i, j in enumerate(order):
        if i < len(a):
            prices[a[i]] *= left[i]
        if j < len(b):
            prices[b[j]] *= right[j]
        if i < len(a) and j < len(b):
            groups.append(sorted((a[i], b[j])))
        else:
            remaining.append(a[i] if i < len(a) else b[j])
    groups.extend(sorted(remaining[t:t+2]) for t in range(0, len(remaining), 2))
    return sorted(groups), prices, tests


def build(inp, bits=38, max_ratio=Q(1)+Q(1, 10**8), checkpoint=None):
    k, q, s = check.target(inp)
    insist(q == 2 and 8 <= bits <= 256 and max_ratio >= 1, "degree or precision")
    if checkpoint is not None:
        check.verify(inp, checkpoint)
        insist(checkpoint["kind"] == "product" and checkpoint["variant"] == "exact",
               "expected an exact checkpoint")
        layers = checkpoint["roots"]
    else:
        layers = isolate(s, max(128, 60+bits))
    points = list(unpack(layers))
    bins, prices, probes = plan(points, bits)
    groups = sorted(bins+[[] for _ in range(k-len(bins))])
    labels = {"matching": groups}
    # Pair exact symmetric positions by magnitude when the disk list permits it.
    # This is only an alternative partition and never an assumption in the proof.
    grid = sorted(range(len(points)), key=lambda i: points[i])
    if len(grid) == 2*k and all(points[i][0] == -points[j][0] and
                             points[i][1:] == points[j][1:]
                             for i, j in zip(grid, grid[::-1])):
        labels["diagonal"] = sorted(sorted((grid[i], grid[-1-i])) for i in range(k))
    norms, bounds = {}, {}
    for row in {tuple(g) for value in labels.values() for g in value}:
        lo, hi, where = block(points, row, bits)
        norms[key(row)] = where
        bounds[tuple(row)] = hi
    chosen = min(labels, key=lambda label: prod(bounds[tuple(g)] for g in labels[label]))
    if checkpoint is None:
        witness = norm(s, 26)[2:]
    else:
        witness = checkpoint["response_norm"]
    proof = dict(kind="product", variant="exact", roots=layers,
                 target_norm=witness, response_norm=witness, polynomial=s,
                 bias=[0, "0"], choice=chosen, bins=labels, norms=norms,
                 compiled=compile_factors(s, points, labels[chosen]),
                 exhaustive=False, dual=dict(prices=prices, probes=probes, max_ratio=max_ratio))
    pair_check.verify(inp, proof)
    return proof


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--resume", type=Path)
    parser.add_argument("--bits", type=int, default=38)
    parser.add_argument("--max-ratio", type=Q, default=Q(1)+Q(1, 10**8))
    args = parser.parse_args()
    insist(all(not p or args.output.resolve() != p.resolve() for p in (args.input, args.resume)),
           "protect the input and checkpoint")
    inp = load(args.input)
    proof = build(inp, args.bits, args.max_ratio, load(args.resume) if args.resume else None)
    save(args.output, proof)
    res = pair_check.verify(inp, load(args.output))
    print(res["choice"], "relative squared loss <=", float(res["ratio_squared"]-1))
