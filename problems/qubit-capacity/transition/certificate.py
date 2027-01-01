"""Check consistency of the two witnesses and the exact manuscript rounding.

This small check reads a log. It does not replace the direct MPFR run.
Pass --replay FILE to check a fresh log from ../checks/strip/verify.py.
"""

import argparse
import json
import re
from fractions import Fraction as Q
from math import isfinite
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
STRIP = HERE.parent / "checks/strip"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def one(pattern, text):
    matches = re.findall(pattern, text, re.MULTILINE)
    require(len(matches) == 1, "Missing or repeated field " + pattern)
    return matches[0]


def fp(s):
    # The independent driver uses 17 significant digits, enough to recover
    # the exact binary64 endpoint from each printed value.
    x = float(s)
    require(isfinite(x), "Nonfinite endpoint")
    return Q(x)


def check(log, q, s):
    a, b = one(r"^Receiver Pauli error (\S+) exponent (\S+)$", log)
    require(Q(a) == q and Q(b) == s, "Different noise or exponent")
    stamp = one(r"^Generated source SHA256 ([0-9a-f]{64})$", log)
    require(stamp == run_path(str(STRIP/"verify.py"))["MODIFIED"], "Different checker")
    require("PASS three-line inequality" in log and "Partial arithmetic" not in log, "Partial grid")
    cells = list(map(int, re.findall(r"^cell (\d+) / 131072, contour intervals \d+$", log, re.M)))
    require(cells == list(range(0, 131073, 4096)), "Grid incomplete")
    intervals = int(one(r"^cell 131072 / 131072, contour intervals (\d+)$", log))
    require(intervals > 0, "Missing contours")
    bal, amp = map(fp, one(r"^balance \[([^,]+), [^\]]+\] amplitude \[([^,]+), [^\]]+\]$", log))
    aff = fp(one(r"^receiver affinity correction <= (\S+)$", log))
    cost, shift = map(fp, one(r"^harmonic cost \[[^,]+, ([^\]]+)\] safe shift (\S+)$", log))
    require(shift >= 0, "Invalid shift")
    cost += 2 * shift
    left = fp(one(r"^three-line margin enclosure \[([^,]+), [^\]]+\]$", log))
    low, amp0, aff0, cost0 = map(Q, ("-0.000880290571411", "0.033482418244158",
                                    "0.018250645253092", "0.047833670946712"))
    floor = Q("2.29717e-7")
    require(bal > low and amp > amp0 and aff < aff0 and cost < cost0, "Printed table")
    margin = low + 2 * amp0 - aff0 - cost0
    require(left > floor and margin > floor, "Strict margin missing")
    return intervals, margin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, default=STRIP/"replay.txt")
    args = parser.parse_args()
    seed = run_path(str(HERE/"exact.py"))
    q, s = seed["NOISE"], seed["EXPONENT"]
    data = json.loads((STRIP/"parameters.json").read_text())
    require(q == Q(data["q"]) == Q(2214489, 10**7), "Pauli probability mismatch")
    require(s == Q(data["s"]) == Q(886863, 10**8), "Exponent mismatch")
    width = seed["WIDTH"]
    two = seed["finite"](q, width, width)
    _, _, limiting, one_mode = seed["assess"](q)
    require(max(two[1], limiting[1]) + Q("9.72e-9") < s < one_mode[0], "Angular sign")
    text = args.replay.read_text()
    count, floor = check(text, q, s)
    if args.replay.resolve() == (STRIP/"replay.txt").resolve():
        require(count == 1965112, "Unexpected count in reference replay")
    for bad in (text.replace("cell 4096 /", "skipped 4096 /"),
                text.replace("exponent .00886863", "exponent .00885027"),
                text.replace("three-line margin enclosure [", "three-line margin enclosure [-")):
        try:
            check(bad, q, s)
        except ValueError:
            continue
        raise ValueError("A negative control passed")
    print("Matched q =", q, "and s =", s, "with both widths", width)
    print("Height cells 131072, verified contour intervals", count)
    print("Exact lower bound from the four printed entries", floor)
    print("All consistency checks and negative controls passed.")


if __name__ == "__main__":
    main()
