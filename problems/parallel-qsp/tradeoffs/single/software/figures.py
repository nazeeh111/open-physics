"""Compare plotted coordinates and the typeset table with checked data.

Run python3 -BSO software/figures.py next to the source files or from
the anc directory of the source archive. The logarithmic plotting test
uses Decimal for display. All certificate decisions use exact arithmetic.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from re import findall

import beta_check

HERE = Path(__file__).resolve().parent.parent
TEX = HERE if (HERE / "single.tex").is_file() else HERE.parent


def need(ok, *why):
    if not ok:
        raise ValueError(why)


def sample_window():
    source = (TEX / "window.tex").read_text()
    [body] = findall(r"plot coordinates \{([^}]*)\};", source)
    pairs = findall(r"\(([\d.]+),([\d.]+)\)", body)
    need(len(pairs) == 101, "window samples")
    p = F(15, 16) ** 15 / 16
    for i, (x, y) in enumerate(pairs):
        t = F(400 + i, 500)
        expected = (t**30 * (1 - t * t) / p) ** 4
        need(F(x) == F(i, 100) and abs(expected - F(y)) <= F(1, 2_000_000), "window", x, y)
    need(
        (F(4, 5) + F(841225, 5_000_000)) ** 2
        < F(15, 16)
        < (F(4, 5) + F(841235, 5_000_000)) ** 2,
        "peak marker",
    )
    print(len(pairs), "window samples and the peak marker")


def tail_factor(q, count):
    x = F(4, 5)
    y = 1 - x
    a = y / count if count else F(0)
    return (x ** (2 * q + 1) + y * a ** (2 * q)) * (
        x ** (2 * q - 3) * (1 - x * x) ** 2 + y * a ** (2 * q - 4) * (1 - a * a) ** 2
    )


def sample_tails():
    source = (TEX / "tail.tex").read_text()
    lines = findall(r"\\foreach \\i/\\y in \{([^}]*)\}", source)
    need(len(lines) == 2, "tail curves")
    for q, line in zip((2, 3), lines, strict=True):
        pairs = findall(r"(\d+)/([-.\d]+)", line)
        for i, ((u, v), count) in enumerate(zip(pairs, (1, 2, 4, 8, 16, 0), strict=True)):
            expected = tail_factor(q, count) / tail_factor(q, 1) - 1
            need(int(u) == i and abs(expected - F(v)) <= F(1, 2_000_000), "tail", q, i, v)
    print(12, "tail ratios")


def read_study():
    files = (HERE / "cases").glob("*.json")
    records = [row for f in files for row in beta_check.verify(beta_check.read(f))]
    need(
        beta_check.table(records).encode("ascii") == (HERE / "cases/results.csv").read_bytes(),
        "study",
    )
    return {(row["k"], row["q"], row["plan"]): row for row in records}


def graphics(rows, folder):
    with localcontext() as ctx:
        ctx.prec = 90
        tex = (folder / "beta_plot.tex").read_text()
        lines = findall(r"plot coordinates \{([^}]*)\};", tex)
        need(len(lines) == 4)
        for line, (name, kind) in zip(
            lines, product(("separate", "paired"), ("range", "raw")), strict=True
        ):
            pairs = findall(r"\(([\d.]+),([\d.]+)\)", line)
            need(len(pairs) == 7)
            for j, (x, y) in enumerate(pairs):
                q = 2 ** (j + 1)
                n = rows[(4, q, name)][kind + "_rounds"]
                y0 = Decimal("0.85") + (Decimal(n).log10() - 6) / 5
                x0 = Decimal("1.25") + Decimal("1.6") * j
                need(
                    Decimal(x) == x0 and abs(Decimal(y) - y0) <= Decimal("5e-6"),
                    q,
                    name,
                    kind,
                    y0,
                )
            if kind == "raw" and name == "paired":
                for q in (16, 32, 64, 128):
                    need(rows[(4, q, name)]["raw_rounds"] < 1200000)
        print("Plot coordinates", len(lines) * 7)
        tex = (
            (folder / "methods.tex")
            .read_text()
            .replace(r"\,", "")
            .replace(r"\Bgroup", "B")
            .replace(r"\Sgroup", "S")
        )
        matches = findall(r"(\d+)\s*& \$([SB])\$ & \$([^$]+)\$ & \$(\d+)\$ & \$(\d+)\$", tex)
        need(len(matches) == 8, len(matches))
        for q, lab, mv, rn, vn in matches:
            row = rows[(4, int(q), "separate" if lab == "S" else "paired")]
            need(int(rn) == row["range_rounds"] and int(vn) == row["raw_rounds"])
            v = Decimal(mv.replace(r"\cdot10^", "e"))
            half = Decimal(1).scaleb(v.as_tuple().exponent) / 2
            a, b = row["V"]
            need(F(v - half) <= a <= b < F(v + half), mv, a, b)
        print("LaTeX table entries", len(matches))


def check_widths():
    source = (TEX / "fixed.tex").read_text()
    rows = findall(
        r"(?m)^\s*(\d+)\s*&\s*(\d+)\s*&\s*\$(4\.\d{6})\$\s*&\s*(\d+)\s*&\s*(\d+)\\\\$", source
    )
    need(len(rows) == 6, "fixed-width comparisons")
    for k, miss, token, left, merged in rows:
        m = int(k) // 2
        j = m - m % 2
        need(
            int(k) == 2 * m and int(miss) == j and int(left) == m - j and 2 * int(merged) == j,
            "row totals",
        )
        level = F(token)
        half = F(1, 2000000)
        s = F(4 ** (m + j) - 1, 4**m - 1)
        need((level - half) ** j < s < (level + half) ** j, "rounding", k)
    print(len(rows), "fixed-width constants")


if __name__ == "__main__":
    check_widths()
    sample_window()
    sample_tails()
    graphics(read_study(), TEX)
