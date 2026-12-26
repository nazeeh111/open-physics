"""Check the published B01 test case against its original integer vertex."""
from fractions import Fraction
from pathlib import Path
import gzip
import json
import re

root = Path(__file__).resolve().parents[1]
group = json.loads(gzip.decompress((root.parent / "checks/cover/tiles/B01.gz").read_bytes()))
box, vertices = group["rectangles"][0]
if box != [22641509, 23038914, 30374999, 30833333] or group["kind"] != "B":
    raise ValueError("unexpected B01 rectangle")
v = vertices[0]
if len(v) != 2 * len(group["atoms"]) + 54:
    raise ValueError("unexpected B01 input length")
raw = v[-54:]
src = (root / "CQC/TileMomentSample.lean").read_text()
chunk = src.split("def raw : Data ℤ where\n", 1)[1].split("\n\ndef enclosure", 1)[0]
nums = [int(s) for s in re.findall(r"-?\d+", chunk)]
if nums != [raw[0]] + raw[6:23] + [0]:
    raise ValueError("incorrect block data")
for sign in [1, -1]:
    h = Fraction(nums[0], 10**11)
    a = [[0] * 5 for _ in range(5)]
    for i in range(3):
        a[i][3] = a[3][i] = Fraction(nums[i + 1], 10**11)
        a[i][4] = a[4][i] = Fraction(nums[i + 4], 10**11)
    pairs = [(i, j) for i in range(3) for j in range(i, 3)]
    for k, (i, j) in enumerate(pairs):
        a[i][j] = a[j][i] = Fraction(nums[k + 7] + sign * nums[k + 13], 10**11)
    a[3][3] = h * Fraction(45, 11)
    a[3][4] = a[4][3] = -sign * a[3][3]
    a[4][4] = h * Fraction(675, 44)
    # Independent order, no interval arithmetic or floating-point inputs.
    for k in range(5):
        if a[k][k] <= 0:
            raise ValueError("nonpositive exact pivot")
        for i in range(k + 1, 5):
            for j in range(k + 1, 5):
                a[i][j] -= a[i][k] * a[k][j] / a[k][k]
    print(f"B01, first vertex, sign {sign:+d}, all five rational pivots positive")
