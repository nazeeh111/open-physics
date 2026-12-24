#!/usr/bin/env python3
"""Check a rounded allocation for the log-convex endpoint family, using exact arithmetic."""
import argparse
from fractions import Fraction as Q
from math import prod

from verify import coefficients, convolution, integer, read, require


def polynomial(ratios):
    """Multiply the normalized quadratics. The resulting interval norm is one."""
    p = [Q(1)]
    for x in ratios:
        # Q_x(-1)=1 and Q_x(1)=x.
        p = convolution(p, [3*(x+1)/8, (x-1)/2, (x+1)/8])
    b = max(Q(1), prod(ratios))
    return [t/b for t in p]


def optimum(weights, k):
    """Integer objective. Last bin recovered from processed count and sum."""
    n = len(weights)
    cap = (n+k-1)//k
    if k >= n:
        return sum(max(x, 0) for x in weights)
    if k == 1:
        return max(sum(weights), 0)
    if k == 2:
        # A set per cardinality. Equal bin labels imply one has size floor(n/2).
        m = n//2
        reachable = [set() for _ in range(m+1)]
        reachable[0].add(0)
        for i, x in enumerate(reversed(weights)):
            for c in range(min(i+1, m), 0, -1):
                reachable[c].update(t+x for t in reachable[c-1])
        total = sum(weights)
        return min(max(0, v)+max(0, total-v) for v in reachable[m])
    states = {((0, 0),)*(k-1)}
    for j, x in enumerate(weights):
        nxt = set()
        for state in states:
            if j-sum(c for c, _ in state) < cap:
                nxt.add(state)
            for i, (c, w) in enumerate(state):
                if c < cap:
                    nxt.add(state[:i]+((c+1, w+x),)+state[i+1:])
        states = nxt
    total = sum(weights)
    return min(sum(max(t, 0) for _, t in row)+max(0, total-sum(t for _, t in row))
               for row in states)


def inspect_endpoint(ratios, k, proof, epsilon=None, expected=None):
    r = coefficients(ratios)
    n = len(r)
    require(n > 0 and all(Q(3, 5) <= x <= Q(5, 3) for x in r), "ratios out of range")
    integer(k, 1)
    require(proof["format"] == "pqsp-endpoints-1" and integer(proof["k"]) == k,
            "format or width")
    require(coefficients(proof["ratios"]) == r, "ratio mismatch")
    eps = Q(proof["epsilon"])
    require((epsilon is None or Q(epsilon) == eps) and 0 < eps <= 1, "tolerance")
    base = 1+eps/(2*n)
    weights = [integer(t) for t in proof["ticks"]]
    require(len(weights) == n, "wrong tick count")
    for a, w in zip(r, weights):
        require(abs(w)*eps <= 4*n and base**w <= a < base**(w+1), "rounding failed")
    bins = proof["bins"]
    require(len(bins) == k and all(len(g) <= (n+k-1)//k for g in bins) and
            sorted(integer(i, 0) for g in bins for i in g) == list(range(n)), "allocation")
    t = sum(max(0, sum(weights[i] for i in g)) for g in bins)
    require(t == integer(proof["price"], 0) == optimum(weights, k), "integer optimality")
    high = prod(max(Q(1), prod(r[i] for i in g)) for g in bins)
    low = base**t
    whole = max(Q(1), prod(r))
    require(low <= high <= (1+eps)*low, "approximation factor")
    if expected is not None:
        require(coefficients(expected) == polynomial(r), "input polynomial mismatch")
    return max(Q(1), low/whole), high/whole


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ratios")
    parser.add_argument("proof")
    parser.add_argument("--threads", type=int, required=True)
    parser.add_argument("--epsilon", required=True)
    parser.add_argument("--polynomial")
    a = parser.parse_args()
    lo, hi = inspect_endpoint(read(a.ratios), a.threads, read(a.proof), a.epsilon,
                              read(a.polynomial) if a.polynomial is not None else None)
    print("K^2 bounds (rounded)", float(lo), float(hi))
