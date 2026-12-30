"""Recompute both cap examples, test alternatives and reject altered records."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json

import cap
from examples import certify_peak


def rejected(call, *args):
    try:
        call(*args)
    except ValueError:
        return 1
    raise ArithmeticError("invalid input accepted")


def main():
    folder = Path(__file__).resolve().parent.parent / "cases"
    for q in (16, 24):
        args = (64, 4, q, Q(1, 32))
        file = folder / f"cap-{q}.json"
        cap.verify(*args, cap.load(file))
        expected = json.dumps(cap.generate(*args), indent=2, sort_keys=True) + "\n"
        cap.need(file.read_text(encoding="utf-8") == expected, "record regeneration")

    # With a very coarse grid relative to the degree, the lower bracket
    # can be zero. Both endpoints then maximize the ordinary factor.
    coarse = (1 << 60, 2, 1 << 59, 0)
    tied = cap.generate(*coarse)
    cap.verify(*coarse, tied)
    cap.need(tied["grid_index"] == 0 and tied["B_squared"] == "1"
             and tied["floor_K_times_10_to_9"] == 10**9
             and tied["sufficient_trials"] == 80000, "tied endpoints")

    # Independent continuous tests for every size of a slot carrying the
    # distinguished root. A pure group peaks at +1 by convexity.
    intervals, attempts, allocations = 0, 0, 0
    inputs = [(16, 0), (16, Q(1, 4)), (17, Q(1, 17)), (21, Q(1, 5))]
    for n, d in inputs:
        base = cap.generate(n, 2, n, d)
        a = Q(base["grid_index"], base["grid_denominator"])

        def ordinary(x):
            return (x + a)**2 + 1

        def special(x):
            return (x - 1 + d)**2

        peaks = []
        for size in range(1, n + 1):
            value = ordinary(-1)**(size-1) * special(-1)
            intervals += certify_peak(((ordinary, size-1), (special, 1)),
                                      Q(-1), Q(1), value)
            peaks.append(value)
        comparison = [v * ordinary(1)**(n-1-j) / peaks[-1]
                      for j, v in enumerate(peaks)]
        for k in (2, 3, 4):
            for q in range((n+k-1)//k, n+1):
                args = (n, k, q, d)
                doc = cap.generate(*args)
                cap.verify(*args, doc)
                best = None
                for counts in product(range(q+1), repeat=k-1):
                    marked = n - sum(counts)
                    if not 1 <= marked <= q:
                        continue
                    allocations += 1
                    cost = comparison[marked-1]
                    if best is None or cost < best:
                        best = cost
                claimed = Q(doc["B_squared"])**doc["K_squared_exponent"]
                cap.need(best == claimed, "allocation mismatch")
                attempts += 1
    args = (64, 4, 24, Q(1, 32))
    doc = cap.generate(*args)
    mutations = 0
    for key, value in doc.items():
        bad = value + 1 if type(value) is int else value + "x"
        mutations += rejected(cap.verify, *args, {**doc, key: bad})
    mutations += rejected(cap.verify, *args, {**doc, "extra": 1})
    mutations += rejected(cap.verify, *args, {**doc, "ordinary_full_slots": True})
    mutations += rejected(cap.distinct, [("n", 12), ("n", 17)])
    for invalid in [(15, 4, 8, 0), (24, 1, 24, 0), (24, 2, 11, 0),
                    (64, 4, 24, Q(-1, 32)), (64, 4, 24, Q(1, 7)),
                    (64, 4, 65, 0), (64, True, 24, 0), (64, 4, 16, 0.01)]:
        mutations += rejected(cap.generate, *invalid)
    print("Cap optima", attempts, "assignments", allocations,
          "Bernstein intervals", intervals, "invalid cases rejected", mutations)


if __name__ == "__main__":
    main()
