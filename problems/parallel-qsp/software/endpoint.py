#!/usr/bin/env python3
"""Certified approximation for rational quadratic inputs with log-convex endpoint norms."""
import argparse
from fractions import Fraction as Q
from pathlib import Path

from endpoint_check import inspect_endpoint, polynomial
from solve import save
from verify import coefficients, integer, read, require


def ticks(r, base):
    """Round a log ratio down by comparisons with rational powers."""
    if r == 1:
        return 0
    if r < 1:
        i = ticks(1/r, base)
        return -i if base**i*r == 1 else -i-1
    lo, hi = 0, 1
    while base**hi <= r:
        lo, hi = hi, hi*2
    while hi-lo > 1:
        m = (lo+hi)//2
        if base**m <= r:
            lo = m
        else:
            hi = m
    return lo


def two(weights):
    """Reachable shifted sums by size, with prefix states for backtracking."""
    n = len(weights)
    m = n//2
    low = min(weights)
    dp = [[1]+[0]*m]
    for i, a in enumerate(weights):
        row = dp[-1].copy()
        for j in range(1, min(i+1, m)+1):
            row[j] |= dp[-1][j-1] << (a-low)
        dp.append(row)
    possible = dp[-1][m]
    # The cost is monotone on each side of the interval with endpoints
    # 0 and sum(weights). The closest reachable sum on either side of 0
    # includes an optimum.
    t = max(0, -low*m)
    candidates = []
    right = possible >> t
    if right:
        candidates.append(t+(right & -right).bit_length()-1)
    left = possible & ((1 << t)-1)
    if left:
        candidates.append(left.bit_length()-1)
    total = sum(weights)

    def cost(v):
        x = v+low*m
        return max(x, 0)+max(total-x, 0)
    target = min(candidates, key=cost)
    bins = [[], []]
    for i in range(n-1, -1, -1):
        if (dp[i][m] >> target) & 1:
            bins[1].append(i)
        else:
            bins[0].append(i)
            target -= weights[i]-low
            m -= 1
    require(m == target == 0, "inconsistent reachable sums")
    return [sorted(group) for group in bins]


def many(weights, k):
    """Unordered bin profiles. Keep one representative allocation for each."""
    h = (len(weights)+k-1)//k
    start = ((0, 0),)*k
    states = {start: ((),)*k}
    for i, a in enumerate(weights):
        nxt = {}
        for state, groups in states.items():
            for j, (n, score) in enumerate(state):
                if n == h or (j and state[j-1] == state[j]):
                    continue
                update = list(zip(state, groups))
                update[j] = (n+1, score+a), groups[j]+(i,)
                profile, new = zip(*sorted(update))
                nxt.setdefault(profile, new)
        states = nxt
    best = min(states, key=lambda state: sum(max(w, 0) for n, w in state))
    return list(map(list, states[best]))


def solve(items, k, epsilon):
    integer(k, 1)
    r = coefficients(items)
    eps = Q(epsilon)
    n = len(r)
    require(0 < eps <= 1 and n > 0, "positive length, epsilon in (0,1]")
    require(all(Q(3, 5) <= x <= Q(5, 3) for x in r), "ratios out of range")
    b = 1+eps/(2*n)
    w = [ticks(x, b) for x in r]
    if k >= n:
        groups = [[i] for i in range(n)]+[[] for _ in range(k-n)]
    elif k == 2:
        groups = two(w)
    else:
        groups = many(w, k)
    price = sum(max(0, sum(w[i] for i in g)) for g in groups)
    return dict(format="pqsp-endpoints-1", ratios=list(map(str, r)), k=k, epsilon=str(eps),
                ticks=w, bins=groups, price=price)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ratios", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--threads", "-k", type=int, default=2)
    parser.add_argument("--epsilon", default="1/20")
    args = parser.parse_args()
    if args.output.exists():
        parser.error("choose a fresh output directory")
    items = read(args.ratios)
    proof = solve(items, args.threads, args.epsilon)
    p = list(map(str, polynomial(coefficients(items))))
    inspect_endpoint(items, args.threads, proof, args.epsilon, p)
    args.output.mkdir(parents=True)
    save(proof, args.output/"proof.json")
    save(p, args.output/"polynomial.json")
    lo, hi = inspect_endpoint(items, args.threads, read(args.output/"proof.json"), args.epsilon,
                              read(args.output/"polynomial.json"))
    print("certified K^2 bracket (rounded)", float(lo), float(hi))
    print("root indices by thread", proof["bins"])


if __name__ == "__main__":
    main()
