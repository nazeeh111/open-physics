#!/usr/bin/env python3
"""Sensitivity check. Change only the reserve norm setting from 32 to 36."""
from fractions import Fraction as Q
from pathlib import Path

from bench import key, suite
from reserve import certify
from reserve_batch import instance
from verify import check, read, require


def repeat(folder):
    dev = [c for c in suite() if c[2] == 2]
    held = [tuple(c) for c in read(folder/"validation-cases.json")]
    changed = []
    for case in dev+held:
        name = key(case)
        p, _ = instance(case)
        first = read(folder/(name+".json"))["feasible"]
        require(first["job"]["accuracy"] == 32, "expected original setting")
        old = check(first, p, 2)
        doc, _, new = certify(p, first["roots"], accuracy=36)
        x = doc["job"]["best"]["bins"] != first["job"]["best"]["bins"]
        if x:
            changed.append(name)
            require(all(t["achieved_squared"][1] <= Q("1.00000001") for t in (old, new)),
                    "a changed allocation misses the threshold")
        print(name, "changed" if x else "same", flush=True)
    require(changed == ["lorentz-16-2-1"], "unexpected precision effect")


if __name__ == "__main__":
    repeat(Path(__file__).resolve().parent.parent/"reserves")
