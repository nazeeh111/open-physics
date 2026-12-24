#!/usr/bin/env python3
"""Allocate repeated rational quadratics by a dynamic program on their multiplicities."""
from argparse import ArgumentParser
from math import prod
from pathlib import Path

from algebra import add, mul, scale
from norms import as_bernstein, halves
from solve import save
from verify import coefficients, integer, read, require


def factors(items):
    require(type(items) is list and items, "expected nonempty list of types")
    Q, counts, seen = [], [], set()
    for a, h, m in items:
        x, y = coefficients([a, h])
        require(y >= 0 and (x, y) not in seen, "distinct types and nonnegative squared heights")
        seen.add((x, y))
        p, q, v, w = x.numerator, x.denominator, y.numerator, y.denominator
        Q.append([p*p*w+q*q*v, -2*p*q*w, q*q*w])
        counts.append(integer(m, 1))
    return Q, tuple(counts)


def derivative(Q, u):
    """Remove repeated factors of each quadratic from the derivative."""
    P, D = [1], [0]
    for q, power in zip(Q, u):
        if power:
            D = add(mul(q, D), mul(P, scale([q[1], 2*q[2]], power)))
            P = mul(P, q)
    return D


def probe(Q, u, B):
    if not sum(u):
        return 0, 1
    row, _ = as_bernstein(derivative(Q, u))
    pending = [(0, B, row)]
    points = set()
    while pending:
        y, r, coeff = pending.pop()
        if min(coeff) >= 0:
            points.add(y+r)
        elif max(coeff) <= 0:
            points.add(y-r)
        elif r == 1:
            points.update((y-r, y, y+r))
        else:
            a, b, _ = halves(coeff)
            pending.extend([(y-r//2, r//2, a), (y+r//2, r//2, b)])

    def value(t):
        return prod((c*B**2+b*B*t+a*t**2)**m for (c, b, a), m in zip(Q, u) if m)
    p, t = max((value(t), t) for t in points)
    require(p > 0, "positive sample required")
    return t, p


def possible(m, n, k, cap):
    low = max(0, n-(k-1)*cap)
    # A nonrecursive search prunes both overfull and unfillable prefixes.
    stack = [((), 0, n)]
    while stack:
        prefix, size, left = stack.pop()
        if len(prefix) == len(m):
            yield prefix
            continue
        count = m[len(prefix)]
        lower = max(0, low-size-left+count)
        for t in range(lower, min(count, cap-size)+1):
            stack.append((prefix+(t,), size+t, left-count))


def average(columns):
    """Return a no-costlier split with at most one distinct vector per parity."""
    columns = list(sorted(columns))
    while True:
        seen = {}
        for i, u in enumerate(columns):
            key = tuple(t % 2 for t in u)
            if key in seen and columns[seen[key]] != u:
                j = seen[key]
                columns[i] = columns[j] = tuple((a+b)//2 for a, b in zip(columns[j], u))
                break
            seen[key] = i
        else:
            return sorted(columns)


def partition(counts, prices, k):
    """Use only a prefix of k-1 bins. The last is forced."""
    start = (0,)*len(counts)
    states = {start: (1, ())}
    n = sum(counts)
    cap = (n+k-1)//k
    for step in range(1, k):
        next_layer = {}
        least = n-(k-step)*cap
        for current, (cost, path) in states.items():
            for u, price in prices.items():
                dest = tuple(a+b for a, b in zip(current, u))
                if sum(dest) < least or any(a > b for a, b in zip(dest, counts)):
                    continue
                changed = cost*price
                if dest not in next_layer or changed < next_layer[dest][0]:
                    next_layer[dest] = (changed, path+(u,))
        states = next_layer
    choices = []
    for a, (cost, path) in states.items():
        u = tuple(c-b for c, b in zip(counts, a))
        if u in prices:
            choices.append((cost*prices[u], path+(u,)))
    return average(min(choices)[1])


def solve(items, k, gap=24):
    integer(k, 1)
    integer(gap, 1)
    Q, m = factors(items)
    n = sum(m)
    cap = (n+k-1)//k
    b = gap+(128*k*n**2).bit_length()
    t, prices = {}, {}
    for u in possible(m, n, k, cap):
        t[u], prices[u] = probe(Q, u, 1 << b)
    if k >= n:
        part = [tuple(int(a == j) for a in range(len(m))) for j in range(len(m))
                for _ in range(m[j])]+[(0,)*len(m)]*(k-n)
    else:
        part = partition(m, prices, k)
    return dict(format="pqsp-counts-1", types=items, k=k, bits=b, gap=gap,
                samples=[[list(u), t[u]] for u in sorted(t)], allocation=list(map(list, part)))


def main():
    from profiles_check import check, report
    p = ArgumentParser(description=__doc__)
    p.add_argument("types", type=Path)
    p.add_argument("proof", type=Path)
    p.add_argument("--threads", "-k", default=2, type=int)
    p.add_argument("--gap", default=24, type=int)
    a = p.parse_args()
    if a.proof.exists():
        p.error("choose a fresh output")
    items = read(a.types)
    doc = solve(items, a.threads, a.gap)
    outcome = check(doc, items, a.threads, a.gap)
    save(doc, a.proof)
    require(check(read(a.proof), items, a.threads, a.gap) == outcome, "saved proof mismatch")
    report(outcome)


if __name__ == "__main__":
    main()
