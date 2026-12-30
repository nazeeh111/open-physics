"""Check the printed rounding cells and plot data against the formulas.

Displayed plot vertices use elementary transcendental functions from the
standard library. Table rounding and the underlying error certificates are
checked with rational arithmetic independently of all plotted coordinates.
"""

import re
from fractions import Fraction as F
from math import cos, cosh, exp, log, log10, pi, sin, sinh, sqrt
from pathlib import Path

import budget
import study
import verify

BASE = Path(__file__).resolve().parent.parent
TEX = BASE if (BASE / "linear.tex").is_file() else BASE.parent


def plots():
    def profile(k, t):
        contrast = 10.0 ** (-t)
        logu = (log(contrast) - log(1 + sqrt(1 - contrast * contrast))) / (2 * k)
        u = exp(logu)
        nodes = [abs(cos((2 * j + 1) * pi / (2 * k))) for j in range(k)]
        logK = sum(log(1 + u * u + 2 * u * x) for x in nodes) - log(2 * (1 + u ** (4 * k))) / 2
        return 1 + 0.1 * t, 1.13 + 0.269 * logK / log(10)

    def vertex(x, y):
        return f"({x:.6f},{y:.6f})"

    def curve(name, pts):
        coords = [vertex(*xy) for xy in pts]
        groups = [" ".join(coords[i : i + 5]) for i in range(0, len(coords), 5)]
        return "\\def\\" + name + "{\n" + "\n".join(groups) + "}\n"

    def points(name, pts):
        return "\\def\\" + name + "{" + ",".join(f"{x:.6f}/{y:.6f}" for x, y in pts) + "}\n"

    width = 5
    theta = [(2 * i + 1) * pi / (2 * width) for i in range(width)]
    beta = log(3) / 10
    ans = ""
    for name, c, d in (("TargetPoints", 1, 0), ("BestPoints", 0.6, 0.2)):
        ans += curve(
            name,
            [
                (
                    4.1 + 3.2 * cos(i * pi / 240),
                    0.85 + 3.5 * (c * cos(width * i * pi / 240) ** 2 + d),
                )
                for i in range(241)
            ],
        )
    ans += "\\def\\EllipseX{" + f"{2.18 * cosh(beta):.6f}" + "}\n"
    ans += "\\def\\EllipseY{" + f"{13 * sinh(beta):.6f}" + "}\n"
    ans += (
        "\\def\\OriginalRoots{"
        + ",".join(f"{11.25 + 2.18 * cos(t):.6f}" for t in theta)
        + "}\n"
    )
    ans += points(
        "ShiftedRoots",
        [
            (11.25 + 2.18 * cos(t) * cosh(beta), 2.65 + s * 13 * sin(t) * sinh(beta))
            for t in theta
            for s in (-1, 1)
        ],
    )
    markers = []
    for k, name in ((32, "CostLarge"), (16, "CostMedium"), (8, "CostSmall")):
        ans += curve(name, [profile(k, i / 2) for i in range(257)])
        v = (1 / k) ** (2 * k)
        markers.append(profile(k, -log10(2 * v / (1 + v * v))))
    ans += points("ScalePoints", markers)
    return ans


def table():
    source = (TEX / "results.tex").read_text()
    rows = dict(study.study(BASE / "cases"))
    count = 0
    for line in source.splitlines():
        if not re.match(r"^\s*\d+ & ", line):
            continue
        k = int(line.split("&")[0])
        tokens = re.findall(r"\$([^$]+)\$", line)
        names = ["exact", "fifth", "near", "scale"]
        for key, token in zip(names, tokens, strict=True):
            mantissa, _, power = token.partition("\\cdot10^")
            fac = 10 ** int((power or "0").strip("{}"))
            center = F(mantissa) * fac
            radius = F(fac, 2 * 10 ** len(mantissa.split(".")[1]))
            lower, upper = rows[f"k{k:02}-{key}.json"]["cost2"]
            verify.require(
                (center - radius) ** 2 <= lower <= upper < (center + radius) ** 2,
                f"Incorrect rounding {k} {key}",
            )
            count += 1
    verify.require(count == 24, "table length")
    example = rows["k05-fifth.json"]
    verify.require(
        verify.sqrt_interval(example["cost2"]) == (121315952239820, 121315952239821),
        "width-five optimum",
    )
    verify.require(
        verify.sqrt_interval([example["implemented2"]] * 2)
        == (121315952239822, 121315952239823),
        "width-five implementation",
    )
    verify.require(example["error_bound"] <= F(1999999999999887, 10**16), "width-five error")
    print("All 24 rounded cells and the width-five example checked.")
    gaps = (TEX / "gaps.tex").read_text()
    groups = re.findall(
        r"(?m)^\s*(\d+)\s*&\s*\$([0-9.]+)\$\s*&\s*\$([0-9.]+)\$\s*&\s*\$10\^\{-(\d+)\}\$", gaps
    )
    verify.require(len(groups) == 6, "unit-budget table length")
    seen = set()
    for k, a, b, power in groups:
        k = int(k)
        record = verify.read(BASE / "cases" / f"k{k:02}-exact.json")
        lo, hi = budget.interval(record, 1, k)
        unit = 10 ** int(power)
        verify.require(F(a) <= lo * unit <= hi * unit <= F(b), "inverse interval")
        verify.require(F(b) - F(a) == F(1, 10**11), "inverse display precision")
        seen.add(k)
    verify.require(seen == {3, 4, 5, 8, 16, 32}, "unit-budget widths")
    print("Six unit-budget intervals checked.")


if __name__ == "__main__":
    table()
    verify.require((TEX / "points.tex").read_text() == plots(), "plot data differ")
    print("Checked 1253 graph vertices, three markers and 15 root positions.")
