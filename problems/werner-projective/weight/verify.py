"""Offline verification of the sparse and eight-axis Werner bounds."""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product

import columns
import replay
import seven
import sphere8


def implications():
    data = sphere8.read()
    p = F(data["eight"], sum(data["weights"]) + data["eight"])
    h = [F(x, data["scale"]) for x in data["response"]]
    assert h[1] > 2 * abs(h[2]) + 3 * abs(h[3])
    assert sum(map(abs, h)) < 1 - F(6, 10**6)
    assert p * sum(h) < F("0.0049")
    a = F(6, 10**8) + p * F(6, 10**6)
    assert a > F(1, 10**7)
    v = F("0.692007")
    target = F(173, 250)
    assert v > target and 1 / v < F("1.445073")
    cube = list(product((-1, 1), repeat=9))
    majority = F(sum(abs(sum(row)) for row in cube), 9 * len(cube))
    assert majority == F(35, 128)
    assert ((v - target) * majority / target + a) / (p * sum(h) + a) > F("0.000591")
    print("Scalar comparisons for 0.692007 and nine-column weights passed.")
    print("The unrestricted threshold at 173/250 remains open.")


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument(
        "--only", choices=("seven", "columns", "replay", "sphere", "scalars")
    )
    arg = ap.parse_args()
    checks = {
        "seven": seven.main,
        "columns": columns.main,
        "replay": replay.main,
        "sphere": sphere8.main,
        "scalars": implications,
    }
    for name, check in checks.items():
        if arg.only is None or arg.only == name:
            print("Running", name, flush=True)
            check()
            print("Passed", name, flush=True)
    if arg.only is None:
        print("Locality holds through 0.692007 with eight axes on one side.")


if __name__ == "__main__":
    main()
