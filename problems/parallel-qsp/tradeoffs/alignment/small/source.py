"""Optional replay of the earlier 60-case benchmark from its full checkout.

The ordinary comparison reads baselines.txt and needs no external checkout.
"""
import argparse
from fractions import Fraction
from pathlib import Path
from random import Random
import sys


def cases():
    rng = Random(19043)
    for i in range(60):
        k, q = ((2, 4), (3, 3), (4, 2))[i % 3]
        a = rng.sample(range(-20, 21), k*q)
        sites = [(x, rng.randrange(8) if j % 2 else 0) for j, x in enumerate(a)]
        yield i, k, q, sites


def instance(k, q, sites):
    roots = [[str(Fraction(a, 60)), str(Fraction(b, 70)), 1] for a, b in sites]
    return dict(k=k, q=q, quadratics=roots)


def assignment(plan, n):
    """One label per occurrence, packets numbered by first appearance."""
    rows = []
    for row, times in plan.items():
        if times != 1 or len(row) != n or set(row) != {0, 1}:
            raise ValueError("not an indexed partition")
        rows.append([i for i, c in enumerate(row) if c])
    if sorted(i for row in rows for i in row) != list(range(n)):
        raise ValueError("missing or duplicated root")
    labels = [""]*n
    for j, row in enumerate(sorted(rows), 1):
        for i in row:
            labels[i] = str(j)
    return "".join(labels)


def regenerate(directory):
    sys.path.insert(0, str(directory.resolve()))
    import factor
    from polish_check import verify
    from polish_search import solve
    from row_model import Model, initial

    if Path(factor.__file__).resolve() != directory.resolve()/"factor.py":
        raise ValueError("incorrect benchmark checkout")
    params = Fraction(1, 40), Fraction(1, 20), Fraction(0)
    yield "case k q x60:h70 coordinate polished flagged"
    for i, k, q, sites in cases():
        data = instance(k, q, sites)
        inventory = factor.inventory(data)
        model = Model(data, inventory, 32)
        if tuple((Fraction(a, 60), Fraction(b, 70)) for a, b in sites) != model.z:
            raise ValueError("site order changed")
        proof = solve(data, inventory, 32)
        state = verify(data, inventory, proof, 32, params)
        polished = model.check(proof["slots"])
        cyclic = initial(model)
        values = ",".join(f"{a}:{b}" for a, b in sites)
        yield (f"{i} {k} {q} {values} {assignment(cyclic, k*q)} "
               f"{assignment(polished, k*q)} {int(state['exact_choice'])}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("factor", type=Path, help="path to tradeoffs/factor")
    ap.add_argument("--match", action="store_true")
    args = ap.parse_args()
    text = "".join(line+"\n" for line in regenerate(args.factor))
    if args.match:
        if text.encode("ascii") != Path(__file__).with_name("baselines.txt").read_bytes():
            raise ValueError("earlier benchmark has changed")
        print("Reproduced all 60 inputs and both earlier allocations.")
    else:
        sys.stdout.write(text)
