"""Adverse controls for the verification programs. No source files are altered."""

import json
import os
import tempfile
from fractions import Fraction
from pathlib import Path

import boxes
import gram


def reject(label, f):
    try:
        f()
    except (ValueError, ArithmeticError, OverflowError) as err:
        print(label, "rejected", str(err)[:100], flush=True)
        return
    raise RuntimeError(label + " escaped")


def controls():
    # Positive diagonal entries alone do not imply positive semidefiniteness.
    reject("indefinite", lambda: gram.positive([[19, 20], [20, 19]], 19))
    reject("null final pivot", lambda: gram.positive([[19, 19], [19, 19]], 19))
    gram.positive([[19, 18], [18, 19]], 19)
    # The formal identities are checked at integer resolution.
    data = json.loads(Path("first.json").read_bytes())
    with tempfile.TemporaryDirectory(prefix="rotation-test-") as name:
        temp = Path(name) / "changed.json"
        data["forms"][0][1][0][0] += 1
        temp.write_text(json.dumps(data))
        reject("one unit in one Gram coefficient", lambda: gram.verify(temp, "c"))
    vertices = list(boxes.read("boxes.dat"))

    def try_change(index, pos, value):
        row = dict(vertices[index])
        row["params"] = row["params"].copy()
        row["params"][pos] = Fraction(value)
        next(boxes.vertex(row, (13, 3, 27, 11), boxes.I("1/10000")))

    reject("observable out of range", lambda: try_change(0, 18, 10))
    reject("negative skew determinant", lambda: try_change(1, 5, "9999999/10000000"))
    reject("bad weight criterion", lambda: try_change(0, 9, "9/10"))
    reject("negative mixture weight", lambda: try_change(10, 17, "100001/100000"))
    for s in (Fraction(-3, 5), Fraction(0), Fraction(2, 7)):
        v = boxes.I(s)
        l, r = v.mark()
        if not (l <= s * 2**51 <= r):
            raise ValueError("directed rounding")
    print("Control checks passed.")


if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parent)
    controls()
