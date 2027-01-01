"""Rebuild and challenge two calibrated reductions, including the height variant."""

from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
from random import Random

from part_check import compare_subset, need, power, read, verify

CASES = Path(__file__).resolve().parent / "cases"


def attainable(items):
    """Only for the two small examples here. A bit per possible integer sum."""
    total = sum(items)
    need(total <= 10000, "example enumeration only")
    bits = 1
    for value in items:
        bits |= bits << value
    return total % 2 == 0 and bool((bits >> (total // 2)) & 1)


def bad(items, doc, change):
    trial = deepcopy(doc)
    change(trial)
    try:
        verify(items, trial)
    except ValueError:
        return
    raise ArithmeticError("damaged reduction accepted")


def replay(generate):
    for name in ("yes", "no"):
        items = read(CASES / (name + ".json"))
        proof = read(CASES / (name + ".record.json"))
        if generate:
            from part_build import build

            need(build(items) == proof, "generated record changed")
        report = verify(items, proof)
        eps = report["epsilon"]
        need(attainable(items) == (name == "yes"), "unexpected source answer")
        low = floor(10000 * (report["lower"] - 1) / eps)
        high = ceil(10000 * (report["upper"] - 1) / eps)
        print(name, "epsilon", eps, "10000*(Z-1)/epsilon in", low, high, flush=True)
        if name == "yes":
            price = compare_subset(items, report, read(CASES / "subset.json"))
            print(
                "minimum rounded and exact class price is at least 1 +",
                floor(10000 * (price - 1) / eps),
                "* epsilon/10000",
                flush=True,
            )
        else:
            residues = {0}
            for z in items:
                residues |= {(s + z) % 4 for s in residues}
            need(residues == {0, 1, 3} and sum(items) // 2 % 4 == 2, "residue check")
        for mutation in (
            lambda d: d.update(n=d["n"] + 1),
            lambda d: d.update(m=True),
            lambda d: d.update(interval=["0", "0"]),
            lambda d: d.update(delta="1"),
            lambda d: d["quadratics"][0].__setitem__(2, 99),
            lambda d: d["quadratics"][-1].__setitem__(1, "1/2"),
            lambda d: d["heights"].__setitem__(0, "1/2"),
            lambda d: d["heights"].pop(),
            lambda d: d.update(optimal=True),
        ):
            bad(items, proof, mutation)
    rng = Random(220)
    for _ in range(120):
        a = F(rng.randrange(300), rng.randrange(1, 300))
        k = rng.randrange(65)
        b = rng.randrange(10, 100)
        l, h = power(a, k, b)
        need(l <= a**k <= h, "dyadic power failed")
    if generate:
        for items in ([1, 1], [1, 2, 3], [3] * 34, [10**20, 10**20]):
            report = verify(items, build(items))
            subset = [0] if len(items) == 2 else [2] if len(items) == 3 else list(range(17))
            compare_subset(items, report, subset)
    print("Both reductions, 18 rejected changes and 120 power enclosures passed.")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument(
        "--generate", action="store_true", help="also regenerate records and try four controls"
    )
    replay(ap.parse_args().generate)
