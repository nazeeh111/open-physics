"""Check the calibration brackets, exponent profiles and sorting restrictions.

Use only integers and exact fractions. The comparisons locate the calibration,
not the minimum norm for a finite degree. See the analytic proof for the bound.
"""

from fractions import Fraction as F
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT.parent if ROOT.name == "anc" else ROOT
GRID = 10**6


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def calibrate(h, m, grid=GRID):
    pairs = m // 2

    def test(j):
        z = ((4 * h * h + 1) * grid + j) ** 2
        tail = z - 4 * j * grid
        need(tail > 0, "nonpositive endpoint value")
        left = h**4 * z**pairs
        right = (h**4 + m) * tail**pairs
        return (left > right) - (left < right)

    lo, hi = 0, grid // 2
    need(test(lo) < 0 < test(hi), "insufficient range")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if test(mid) < 0:
            lo = mid
        else:
            hi = mid
    need(test(lo) < 0 < test(hi), "calibration endpoints not strict")
    for j in (0, lo, hi, grid // 2):
        eta = F(j, grid)
        d = 2 * h * h + (1 + eta) / 2
        need(d > eta and 0 <= eta <= F(1, 2), "monotonicity")
        q_half = d * d - (1 + eta) / 2 + F(1, 4)
        q_one = d * d - eta
        need(q_half - q_one == eta / 2 - F(1, 4) <= 0, "convexity endpoint")
    return (h, m, f"0.{lo:06d}", f"0.{hi:06d}", pairs)


def alpha(u, v):
    return max(min(max(0, 1 - 2 * u), v) / F(2), max(0, 1 - 4 * u) / F(4))


def profiles():
    for i in range(257):
        u, v = F(i, 512), F(i, 256)
        need(alpha(u, 1) == F(1, 2) - u, "left solid profile")
        need(alpha(u, 0) == max(0, F(1, 4) - u), "left dashed profile")
        expected = F(1, 8) if v <= F(1, 4) else F(3, 8) if v >= F(3, 4) else v / 2
        need(alpha(F(1, 8), v) == expected, "right profile")
    drawing = (TEX / "powers-figure.tex").read_text()
    for line in (
        "(0,.5)--(.5,0)",
        "(0,.25)--(.25,0)--(.5,0)",
        "(0,.125)--(.25,.125)--(.75,.375)--(1,.375)",
    ):
        need(line in drawing, "figure coordinates")
    print("Three exponent profiles checked at 771 rational points")


def scope():
    """Two degree patterns violate the sorting rule outside its hypotheses."""
    a, x = F(1, 39), -F(142, 143)
    gain = (1 + a) / (1 - a)
    need(gain == F(20, 19) and gain**87 < 88, "ordinary gain at s=88")
    at_x = (a - x) / (1 - a)
    need(at_x == F(23, 22) and (x + 1) / 2 == F(1, 286), "test point")
    for degrees in ((132, 132), (132, 131, 1)):
        n = sum(degrees)
        need(n == 3 * 88 and n - sum(degrees[:3]) == 0, "counting rule")
        # One of the largest two slots has at most one of the three markers.
        for q in degrees[:2]:
            need(gain**q > 1, "unmarked slot at -1")
            need((x + 1) / 2 * at_x**(q - 1) > 1, "marked slot at test point")
    print("Both degree restrictions checked on the same 264 roots")


def main():
    table = (TEX / "calibration.tex").read_text()
    for h in [1, 2]:
        for odd in [0, 1]:
            row = calibrate(h, 512 * h**4 + odd)
            entry = "&".join(map(str, row)) + r"\\"
            need(re.sub(r"\s+", "", table).count(entry) == 1, "table mismatch")
            print(*row)
    profiles()
    scope()


if __name__ == "__main__":
    main()
