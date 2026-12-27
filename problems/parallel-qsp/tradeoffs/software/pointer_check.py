"""Verify the pointer/count score against the input with rational arithmetic."""
import argparse
from fractions import Fraction as Q
from math import comb
from check import insist, load, target, rational, nat, plus, multiply


def verify(inp, proof):
    k, q, a = target(inp)
    n = k-1
    out = [0]
    total = Q(0)
    cheb = [[1], [0, 1]]
    for j in range(2, 2*q+1):
        cheb.append(plus([0]+[2*v for v in cheb[-1]], [-v for v in cheb[-2]]))
    for group in proof["terms"]:
        m = nat(group["step"], 1)
        insist(m <= 2*q, "count effect degree")
        b = rational(group["bound"])
        rows = [[rational(v) for v in row] for row in group["rows"]]
        insist(len(rows) == k and b > 0, "count coverage")
        for row in rows:
            insist(0 < len(row) <= 2*q and sum(map(abs, row)) <= b, "pointer range")
        total += b
        # For a grid of 4q+1 angles the symmetrized Fejer measurement multiplies
        # frequency r by exactly (1-r/(2q)). There are no wraparound terms.
        means = []
        for row in rows:
            p = [0]
            for r, v in enumerate(row):
                if v:
                    p = plus(p, [u*v*Q(2*q-r, 2*q) for u in cheb[r]])
            means.append(p)
        # Recover the ordinary-power representation in the coin probability
        # by finite differences. The submitted count polynomial may have
        # cancellations, so all differences through order n are checked.
        powers = []
        for j in range(n+1):
            powers.append([comb(n, j)*x for x in means[0]])
            means = [plus(v, [-x for x in u]) for u, v in zip(means, means[1:])]
        coin = [Q(x, 2) for x in plus([1], cheb[m])]
        value = [0]
        for p in reversed(powers):
            if any(value):
                value = multiply(value, coin)
            value = plus(p, value)
        out = plus(out, value)
    insist(total == rational(proof["bound"]), "total pointer range")
    insist(not any(plus(out, [-x for x in a])), "pointer identity")
    return total


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input")
    ap.add_argument("proof")
    args = ap.parse_args()
    print("certified range", verify(load(args.input), load(args.proof)))
