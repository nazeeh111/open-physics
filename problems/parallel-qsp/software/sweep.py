#!/usr/bin/env python3
"""Two-sided compression for a certified approximation to a direct product.

The worst-case bound is quasipolynomial at fixed k, with large constants.
Use solve.py for the usual moderate-degree exact benchmarks.
"""
import argparse
from bisect import bisect_right
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

from norms import Domain
from solve import save
from verify import integer, read, require


def matrix(data, k, eps):
    n = data.n
    h = eps/(64*n*n)
    delta = eps/(64*k*n)
    unit = 1 << (((64*n)//delta-1).bit_length())
    if unit*delta < 64*n:
        unit *= 2
    N = isqrt((64*n*n)//eps)
    N += int(N*N*eps < 64*n*n)
    B = data.B
    require(4*unit <= h*B, "increase root bits")
    nodes = [Q(N*N-t*t, N*N+t*t) for t in range(N+1)]
    probes = sorted(set(nodes+[-x for x in nodes]))
    order = sorted(range(n), key=data.z.__getitem__)
    positions = [Q(data.z[i][0], B) for i in order]
    levels = [bisect_right(positions, x) for x in probes]
    rows = []
    # Values only proposed here. sweep_check proves entrywise accuracy
    # with integer comparisons and a remainder bound.
    with localcontext() as ctx:
        ctx.prec = unit.bit_length()+24
        for i in order:
            a, b = data.z[i]
            den = a*a+(B+b)**2
            row = []
            for x in probes:
                v = ((x*B-a)**2+(B*h+b)**2)/den
                log = (Decimal(v.numerator)/Decimal(v.denominator)).ln()
                row.append(round(log*unit/2))
            rows.append(row)
    return order, levels, rows, unit*delta//1


def diagram(rows, k, levels, tolerance, reverse):
    n, length = len(rows), len(levels)
    M = (n+k-1)//k
    words = [[] for _ in range(n+1)]
    edges = [[] for _ in range(n)]
    fields = [[] for _ in range(n+1)]
    start, step = (n, -1) if reverse else (0, 1)
    words[start].append([])
    fields[start].append([[0]*length for _ in range(k)])
    for u in range(start, n-start, step):
        v = u+step
        j = min(u, v)
        by_count = defaultdict(list)
        active = [i for i, t in enumerate(levels) if (t <= v if reverse else t >= v)]
        for word, f in zip(words[u], fields[u]):
            out = []
            for c in range(k):
                if word.count(c) == M:
                    out.append(-1)
                    continue
                candidate = [c]+word if reverse else word+[c]
                bins = tuple(candidate.count(t) for t in range(k))
                g = f[:]
                g[c] = [a+b for a, b in zip(f[c], rows[j])]
                for r in by_count[bins]:
                    target = fields[v][r]
                    if all(abs(g[t][x]-target[t][x]) <= tolerance
                           for t in range(k) for x in active):
                        out.append(r)
                        break
                else:
                    r = len(words[v])
                    out.append(r)
                    by_count[bins].append(r)
                    words[v].append(candidate)
                    fields[v].append(g)
            edges[j].append(out)
    return dict(words=words, edges=edges), fields


def path_minimum(left, right, before, after, levels, k):
    """Propagate attained maxima in increasing layer order."""
    n = len(left["edges"])
    groups = [[j for j, t in enumerate(levels) if t == i] for i in range(n+1)]
    # A numerical sentinel is unnecessary even when the extreme layers have no grid.
    empty = (None,)*k
    current = {(0, j, empty): [] for j in range(len(after[0]))}
    for i in range(n+1):
        if i < n:
            links = defaultdict(list)
            for j, row in enumerate(right["edges"][i]):
                for c, previous in enumerate(row):
                    if previous >= 0:
                        links[previous].append((c, j))
        nxt = {}
        block = groups[i]
        scores = {}
        for (a, b, past), word in current.items():
            if block:
                if (a, b) not in scores:
                    f, g = before[i][a], after[i][b]
                    scores[a, b] = tuple(max(f[t][p]+g[t][p] for p in block) for t in range(k))
                inc = scores[a, b]
                best = inc if past == empty else tuple(map(max, past, inc))
            else:
                best = past
            if i == n:
                nxt[sum(best)] = word
            else:
                for c, j in links[b]:
                    r = left["edges"][i][a][c]
                    if r != -1:
                        nxt.setdefault((r, j, best), word+[c])
        current = nxt
    value = min(current)
    return value, current[value]


def approximate(record, epsilon):
    eps = Q(epsilon)
    require(0 < eps <= 1, "expected epsilon in (0,1]")
    data = Domain(record["roots"], record["job"]["accuracy"])
    k = integer(record["job"]["k"], 2)
    require(k <= data.n, "use singletons for k>D")
    order, levels, rows, tolerance = matrix(data, k, eps)
    left, before = diagram(rows, k, levels, tolerance, False)
    right, after = diagram(rows, k, levels, tolerance, True)
    score, word = path_minimum(left, right, before, after, levels, k)
    groups = [[order[i] for i, c in enumerate(word) if c == t] for t in range(k)]
    return dict(format="pqsp-sweep-1", epsilon=str(eps), k=k, matrix=rows,
                left=left, right=right, score=score, word=word, witness=data.witness(groups))


def main():
    from sweep_check import audit
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", type=Path, help="root certificate from solve or vandermonde")
    parser.add_argument("output", type=Path)
    parser.add_argument("--epsilon", default="1/4")
    args = parser.parse_args()
    if args.output.exists():
        parser.error("choose a fresh output")
    src = read(args.roots)
    rec = approximate(src, args.epsilon)
    result = audit(src, rec, epsilon=args.epsilon)
    save(rec, args.output)
    require(read(args.output) == rec, "allocation readback mismatch")
    print("States", result["states"], "K^2 bounds (rounded)", *map(float, result["bounds"]))


if __name__ == "__main__":
    main()
