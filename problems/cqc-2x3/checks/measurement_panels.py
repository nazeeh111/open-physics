"""Check the binary detector formula and the five panels in measurement.tex.

Only standard-library rational arithmetic is used. The continuum statements
and the limit at a pure input are proved in the paper. Run from any directory
with Python 3.10 or later.
"""

import re
import tarfile
from fractions import Fraction as F
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def circle(t):
    return 2 * t / (1 + t * t), (1 - t * t) / (1 + t * t)


def test_binary():
    # Rational parametrization of b, c and their complementary lengths.
    # The reciprocal Fisher ratio is minimized by completing a square.
    values = [circle(F(i, 37)) for i in range(1, 38)]
    count = 0
    for b, x in values:
        for c, y in values:
            if b < c:
                continue
            d = b * c
            w = c / (b + c)
            require(-w * b + (1 - w) * c == 0, "balance")
            require(w * b * b + (1 - w) * c * c == d, "second moment")
            if d == 1:
                require(b == c == 1, "projective endpoint")
                continue
            gamma = (1 - d + x * y) / 2
            point = (b - c) / (2 * gamma)
            require(0 <= point <= 1, "optimizer")
            rate = d / (d + gamma)
            require(d <= rate <= 2 * d / (1 + d), "band")
            require((rate == d) == (b == c), "lower curve")
            require((rate == 2 * d / (1 + d)) == (b == 1), "upper curve")
            # Both sides are quadratic in z.
            for z in [-F(1), F(0), F(1)]:
                left = (1 - b * z) * (1 + c * z)
                right = (d + gamma) * (1 - z * z) + gamma * (z - point) ** 2
                require(left == right, "square identity")
            if point < 1:
                fisher = w * b * b / (1 - b * point) + (1 - w) * c * c / (1 + c * point)
                require((1 - point**2) * fisher == rate, "interior maximum")
            else:
                require(2 * w == rate, "boundary limit")
            count += 1
    require(count == 702, count)
    print(count, "binary examples, the two endpoints and the square identity passed.")


def test_panels():
    paper = Path(__file__).resolve().parents[1] / "paper"
    source = (paper / "measurement.tex").read_text()
    with tarfile.open(paper / "arxiv" / "measurement.tar.gz", "r:gz") as archive:
        names = [
            "measurement.tex",
            "anc/algebra.py",
            "anc/example.py",
            "anc/diagnostics.py",
        ]
        require(
            archive.getnames() == names and all(a.isfile() for a in archive), "members"
        )
        require(archive.extractfile(names[0]).read() == source.encode(), "TeX source")
    labels = re.findall(r"\\label\{fig:([a-z]+)\}", source)
    require(labels == ["band", "pole", "flags", "trine", "region"], "figure order")
    # The three equal-length trine bars represent probabilities 1/3.
    # In the second row one is absent and the other two are longer.
    unit, wide = F("0.72"), F("1.08")
    require("++(.72,.32)" in source and "++(1.08,.32)" in source, "bar dimensions")
    require(3 * unit == 2 * wide, "probability normalization")
    vertices = [(0, 0), (1, 0), (1, F(1, 3)), (0, F(2, 3))]
    require("(0,0) -- (1,0) -- (1,1/3) -- (0,2/3)" in source, "vertex order")
    for s, t in vertices:
        require(0 <= s <= 1 and t >= 0 and s + 3 * t <= 2, "region")
        require(sum([s == 0, s == 1, t == 0, s + 3 * t == 2]) == 2, "vertex")
    for i in range(81):
        d = F(i, 80)
        require(d <= 2 * d / (1 + d) <= 1, "curve")
    require("2*\\u/(1+\\u)" in source and "samples=81" in source, "plot formula")
    print(
        "Source bundle, 81 upper-curve values, trine proportions and four vertices passed."
    )


if __name__ == "__main__":
    test_binary()
    test_panels()
