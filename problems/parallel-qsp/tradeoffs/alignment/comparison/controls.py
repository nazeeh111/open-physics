"""Small negative controls, with no alterations to the saved certificates."""
from copy import deepcopy
from compare import (HERE, REFERENCE, allocate, probe_check, read, reassign,
                     require, verify)


def reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise ArithmeticError(f"{function.__name__} accepted an invalid test")


def main():
    doc = probe_check.read(REFERENCE / "peak-7.json")
    ref = probe_check.read(REFERENCE / "peak-7.proof.json")
    data = {"k": doc["k"], "quadratics": doc["types"]}
    base = read(HERE / "receipts" / "peak-7.json")
    other = read(HERE / "paired" / "peak-7.json")
    altered = deepcopy(ref)
    altered["take"][0] += 1
    reject(probe_check.verify, doc, altered)
    reject(probe_check.verify, probe_check.read(REFERENCE / "move-7.json"), ref)
    wrong = {"k": 2, "sites": doc["types"]}  # nonsquared heights
    for proof in (base, other):
        reject(verify, wrong, proof)
        altered = deepcopy(proof)
        altered["bounds"]["log_cost"][0] += 1
        reject(verify, data, altered)
    changed = deepcopy(data)
    changed["quadratics"][2][0] = "-1/16"
    reject(reassign, changed, base["rows"])
    reject(reassign, {"k": 2, "quadratics": [[0, 1, 2]]}, [[1], [1]])
    reject(reassign, {"k": 2, "quadratics": [[1, 0, 2], [-2, 9, 1], [2, 9, 1]]},
           [[2, 0, 0], [0, 1, 1]])
    rows, _ = allocate(data)
    require(base["rows"] == rows and other["rows"] == reassign(data, rows),
            "failed to reproduce both valid layouts")
    print("Passed nine rejection checks and reproduced both peak-7 assignments.")


if __name__ == "__main__":
    main()
