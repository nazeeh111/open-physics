#!/usr/bin/env python3
"""An a priori integer-size check for the ordinary square accumulator."""
from itertools import permutations
from pathlib import Path
from runpy import run_path

L = run_path(str(Path(__file__).with_name("ledger.py")))
check = L["CHECK"]


def size(doc):
    # Absolute sum of all column products before sign cancellations.
    weights = L["WORDS"]["weight"]
    axes = [(0,) + p for p in permutations((1, 2, 3))]
    n = [sum(abs(weights(i, p)) for p in axes) for i in range(4)]
    check(n == [6, 8, 4, 6], "axis norms")
    bound = 0
    for desc, f in doc["squares"]:
        coeff = [n[i]*n[j] for _, i, j in desc]
        for col in zip(*f, strict=True):
            total = sum(c*abs(t) for c, t in zip(coeff, col, strict=True))
            bound += 4*total**2
    check(bound == 10933719838230010134965808173646976, "absolute sum")
    check(bound < 2**114, "signed accumulator capacity")
    print("Absolute sum before collecting ordinary coefficients", bound, flush=True)
    return bound


if __name__ == "__main__":
    size(L["read_source"]())
