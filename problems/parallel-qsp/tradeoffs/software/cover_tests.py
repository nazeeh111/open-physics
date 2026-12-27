"""Independent small exact-cover oracle and corruption tests."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
import check
from check import insist, load
from cover_check import covers, verify, branch_prices, nonnegative, Limit

BASE = Path(__file__).resolve().parent.parent/"covers"


def reject(call):
    try:
        call()
    except (ValueError, TypeError, Limit):
        return
    raise AssertionError("unproved result accepted")


def oracle():
    rng = Random(19043)
    total = 0
    for n, q in [(6, 2), (8, 2), (6, 3), (9, 3), (8, 4), (10, 5)]:
        splits = list(check.all_splits(n, n//q, q))
        plans = [tuple(sum(1 << i for i in row) for row in split) for split in splits]
        for _ in range(20):
            score = {sum(1 << i for i in row): rng.randrange(10, 51)
                     for row in combinations(range(n), q)}
            groupings = []
            for count in (0, 1, 2):
                if count:
                    parts = list(rng.choice(plans))
                    if len(parts) >= 3 and rng.randrange(2):
                        a, b = parts.pop(), parts.pop()
                        parts.append(a | b)
                    groupings.append(frozenset(parts))
                ref = tuple(groupings)
                # Directly enumerate labelled exact partitions. Exempt only
                # those contained wholly in one certified family.
                valid = [prod(score[m] for m in p) for p in plans if not any(
                    all(any(m & g == m for g in fam) for m in p) for fam in ref)]
                insist(bool(valid), "vacuous test")
                minimum = Q(min(valid), 10**(n//q))
                scale = 10**12
                for needed in (minimum-Q(1, 1000), minimum+Q(1, 1000)):
                    target = int(needed*scale)
                    items = [(v*(scale//10), tuple(i for i in range(n) if mask & (1 << i)))
                             for mask, v in score.items() if v*(scale//10) < target]
                    good, _ = covers(items, n, q, target, scale, ref, 100000)
                    insist(good == (minimum >= needed), "branch versus full partition")
                    total += 1
    return total


def cuts():
    # Cheap pairs must cross between two odd sets at least once. The
    # unbranched price vector charges 1. Raising each of the first three
    # weights to 2 and charging 1/4 per internal pair proves a factor 2.
    items = [(100 if (i < 3) == (j < 3) else 200, (i, j))
             for i, j in combinations(range(6), 2)]
    leaf = dict(weights=[8]*3+[4]*3, penalties=[[0, 1]])
    proof = dict(denominator=4, subsets=[[0, 1, 2]], tree=[0, 1, leaf, leaf])

    def replay(tree, t=200):
        return branch_prices(items, 6, 2, t, 100, None, 2000, tree)

    insist(replay(proof) == (3, 0), "subset price")
    reject(lambda: replay(proof, 201))
    for change in [lambda p: p["tree"][2].update(weights=[9]*6),
                   lambda p: p.update(subsets=[[0, 0, 1]]),
                   lambda p: p["tree"][3].update(penalties=[[0, 5]]),
                   lambda p: p["tree"].__setitem__(1, 0),
                   lambda p: p.update(subsets=[[0, 1, 6]])]:
        p = deepcopy(proof)
        change(p)
        reject(lambda: replay(p))
    # A strict interior maximum must not be mistaken for an endpoint.
    insist(not nonnegative([Q(1, 8), -1, 1]), "interior valley missed")
    insist(nonnegative([Q(1, 4), -1, 1]), "midpoint subdivision")


def rejection():
    root = BASE/"cheb-4-3"
    inp, obj = (load(root/f) for f in ("input.json", "proof.json"))
    insist(verify(inp, obj)["optimal"], "missing reference proof")
    changes = [lambda p: p.update(threshold=1),
               lambda p: p.update(exclude_selected=1),
               lambda p: p.update(prices=[10**80]*12),
               lambda p: p.update(prices=p["prices"][1:]),
               lambda p: p.update(probes=[[0, 0], [0, 1]]),
               lambda p: p.update(probes=[[0, p["grid"]+1]]),
               lambda p: p.update(probes=[[220, 1]]),
               lambda p: p.update(exclude_selected=False, threshold=p["threshold"]*3),
               lambda p: p["direct"].update(choice="unverified")]
    for f in changes:
        obj2 = deepcopy(obj)
        f(obj2)
        try:
            verify(inp, obj2)
        except (ValueError, KeyError, TypeError, Limit):
            continue
        raise AssertionError("corruption accepted")
    reject(lambda: verify(inp, obj, budget=0))
    return len(changes)+1


if __name__ == "__main__":
    print("Independent comparisons", oracle())
    cuts()
    print("Subset price and subdivision tests passed")
    print("Rejected mutations and budget exhaustion", rejection())
