"""Exercise independent certificate acceptance and strict rejection."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from random import Random
from pathlib import Path
import sys

from guarantee import allocate
from saving import check, make, validate
from packet_io import require, read

ROOT = Path(__file__).resolve().parents[1]


def reject(data, plan):
    try:
        check(data, plan)
    except ValueError:
        return
    raise ArithmeticError("accepted an invalid certificate")


def trials():
    rng = Random(7052027)
    seen = Counter()
    for _ in range(360):
        sites = [[str(Q(rng.randint(-9, 9), rng.randint(1, 7))),
                  str(Q(rng.randint(0, 4), rng.randint(1, 11))),
                  rng.randint(1, 4)] for _ in range(rng.randint(2, 10))]
        n = sum(i[2] for i in sites)
        for k in sorted({2, rng.randint(2, n), n, (n+1)//2+1}):
            data = {"k": k, "quadratics": sites}
            rows, meta = allocate(data)
            method = validate(data, rows)
            seen[meta["path"], method] += 1
            check(data, make(data, None))
    print("Verified", sum(seen.values()), sorted(seen.items()))
    for k, delta in product((2, 3, 5, 11), (0, 1, 17)):
        data = {"k": k, "sites": [[-1, 10**2500+delta], [0, 1], [1, 10**2500]]}
        check(data, make(data, None))
    print("Twelve inventories with 2501-digit counts passed")
    # The same signed inequalities apply after arbitrary packet permutation.
    for k in (2, 3, 4, 5):
        data = {"k": k, "sites": [[-1, k], [1, k]]}
        good = make(data, 15)
        out = check(data, good)
        require(out["verified_by"] == "overlap" and out["norms"], "symmetric assignment")
        for j in range(7):
            bad = deepcopy(good)
            if j == 0:
                bad["input"] = "no"
            if j == 1:
                bad["rows"][0][0] = True
            if j == 2:
                bad["rows"][0][0] += 1
            if j == 3:
                bad["norms"]["result"]["log_cost"][0] += 1
            if j == 4:
                bad["norms"]["result"]["witnesses"].pop()
            if j == 5:
                bad["version"] = "invalid"
            if j == 6:
                bad["rows"][0:2] = [[2, 0], [0, 2]]
                bad["norms"] = None
                if k > 2:
                    # Keep every row as unbalanced in sign as counts allow.
                    bad["rows"] = [[2, 0], [0, 2]]*(k//2) + [[1, 1]]*(k%2)
            reject(data, bad)
    print("Rejected 28 alterations including balanced tables with lost savings")


def main():
    for invalid in (0, False, 3, 61, "12", []):
        try:
            make({"k": 2, "sites": [[-1, 6], [1, 4]]}, invalid)
        except ValueError:
            continue
        raise ArithmeticError("invalid norm precision")
    trials()
    for file in sorted((ROOT/"comparison"/"source").glob("*.json")):
        if file.name.endswith(".proof.json"):
            continue
        case = read(file)
        data = {"k": case["k"], "quadratics": case["types"]}
        check(data, make(data, None))
    print("Checked certificates on the reflected filters")
    sys.path.insert(0, str(ROOT/"small"))
    from source import instance
    from compare import panel
    seen = Counter()
    for _, k, q, roots, *_ in panel():
        data = instance(k, q, roots)
        seen[check(data, make(data, None))["verified_by"]] += 1
    require(sum(seen.values()) == 60, "panel")
    print("Checked the small panel", sorted(seen.items()))


if __name__ == "__main__":
    main()
