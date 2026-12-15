"""Exact finite checks of Section 2.1. Python 3.11+, standard library."""
from fractions import Fraction
from itertools import product
from random import Random


def check(ok, description):
    if not ok:
        raise ArithmeticError(description)


def signs():
    # Normalize the cutoff to 1. Include both sides of jump points, exact
    # multiples of the period, negative energies, equal energies and |x-y| = 1.
    grid = sorted({Fraction(a, b) for b in range(1, 6) for a in range(-3*b, 4*b)})
    arguments = set(grid) | {1+x for x in grid}
    points = sorted({Fraction(0), Fraction(2)} | {x % 2 for x in arguments})
    intervals = [(u, (u-v)/2) for v, u in zip(points, points[1:])]
    check(sum(w for _, w in intervals) == 1, "partition")
    sign = {(x, z): -1 if ((x-z)//2) % 2 else 1 for x in arguments for z, _ in intervals}
    count = 0
    for x, y in product(grid, repeat=2):
        if abs(x-y) <= 1:
            average = sum(w*sign[x, z]*sign[y+1, z] for z, w in intervals)
            check(average == x-y, (x, y, average))
            count += 1
    print(f"Verified the signed average on {count} in-band energy pairs.")


def decompose(support, weight, rng):
    # Empty supports can only contribute scalars. Repeated labels stay separate.
    remaining = {j for j, s in enumerate(support) if s}
    w = list(weight)
    recovered = [Fraction(0)] * len(w)

    def overlap(j):
        return sum(w[l] for l in remaining if support[j] & support[l])

    budget = max(map(overlap, remaining), default=0)
    sites = set().union(*support)
    g = max((sum(w[j] for j in remaining if i in support[j]) for i in sites), default=0)
    k = max(map(len, support), default=0)
    check(budget <= k*g, "incidence bound")
    while remaining:
        family = []
        order = sorted(remaining)
        rng.shuffle(order)
        for j in order:
            if all(support[j].isdisjoint(support[l]) for l in family):
                family.append(j)
        check(all(any(support[j] & support[l] for l in family) for j in remaining),
              "maximality")
        i = min(family, key=w.__getitem__)
        delta = w[i]
        for j in family:
            w[j] -= delta
            recovered[j] += delta
        remaining.remove(i)
        budget -= delta
        check(budget >= 0 and min(w) >= 0, "nonnegative residual")
        check(all(overlap(j) <= budget for j in remaining), "decreasing overlap budget")
    check(recovered == [v if s else 0 for v, s in zip(weight, support)], "reconstruction")


def matchings():
    rng = Random(2635)
    count = 0
    for labels in product([set(), {0}, {1}, {0, 1}], repeat=3):
        for weights in product([Fraction(0), Fraction(1, 3), Fraction(1)], repeat=3):
            decompose(labels, weights, rng)
            count += 1
    for _ in range(800):
        labels = [{i for i in range(6) if rng.randrange(4) == 0} for _ in range(rng.randrange(14))]
        weights = [Fraction(rng.randrange(15), rng.randrange(1, 9)) for _ in labels]
        decompose(labels, weights, rng)
    print(f"Verified the disjoint-family reduction on {count} triples and 800 random families.")


if __name__ == "__main__":
    signs()
    matchings()
