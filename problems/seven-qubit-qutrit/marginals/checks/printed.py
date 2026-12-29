"""Compare the mathematical tables in the TeX files with the recovered data."""
from pathlib import Path
from fractions import Fraction
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import facets
import layers


def require(a, msg):
    if not a:
        raise ValueError(msg)


def read_table(tex, columns):
    """Read the integer cells between the midrule and bottomrule of one table."""
    body = tex.split(r"\midrule")[1].split(r"\bottomrule")[0].strip()
    rows = {}
    for raw in body.splitlines():
        require(raw.endswith(r"\\"), "bad row terminator")
        line = raw[:-2].replace(r"\,", "").replace("$", "")
        cells = line.split("&")[:columns]
        require(len(cells) == columns, "column count")
        i, *z = map(int, cells)
        require(i not in rows, "duplicate row")
        rows[i] = z
    return rows


def forms(text, fact):
    signs = read_table(text, 11)
    require(signs.keys() == fact.keys(), "square list")
    for num, b in fact.items():
        q = sum(x*x for x in b)
        require(signs[num] == [*b, q, (q-1)//2], f"printed coefficients of row {num}")


def check(folder, fact, cases):
    # A source bundle places the ancillary files in anc/. A checkout places
    # the directories next to the .tex files.
    parent = folder.parent
    src = parent.parent if parent.name == "anc" else parent

    def read(name):
        return (src / (name + ".tex")).read_text(encoding="utf8")

    forms(read("facets"), fact)
    table = read_table(read("separation"), 8)
    require(table.keys() == cases.keys(), "support list")
    for m, (scale, blocks, eq) in cases.items():
        L, b, c, e = layers.TABLE[m]
        count = sum(len(a[-1]) for a in blocks)
        require(table[m] == [L, scale, count, len(eq), b, c, e], f"printed layer {m}")
    # Verify the numerical labels of the five horizontal bars and their
    # individual upper bounds by integer inequalities.
    chart = read("figures").split(r"\newcommand{\certificateplot}", 1)[1]
    fields = re.findall(r"([3-7])/(\d{2})/(\d{2})/(\d{3})", chart)
    require([int(q[0]) for q in fields] == list(range(3, 8)), "gap plot")
    for row in fields:
        m, first, second, cap = map(int, row)
        L, a, b, c = layers.TABLE[m]
        require(10000*a*a <= 9*L*first*first, "first bar")
        require(20000*layers.EPS*b*b <= 3*L*second*second, "second bar")
        require(4000*c*layers.EPS < 3 and 10*(first+second)+3 == cap < 999, "bar total")
    print("All five plotted upper bounds checked.")
    example = " ".join(read("directions").split())
    require(r"\texttt{B 1 01110000 4 2 1 1}" in example and
            r"\texttt{1053321}" in example and
            (1, "01110000", 4, 2, [[1053321]]) in cases[3][1], "worked example")
    print("Both printed tables match. Verified seven square rows, five layer rows and one example.")


def weighted(text_folder, norm):
    parent = text_folder.parent
    src = parent.parent if parent.name == "anc" else parent
    text = (src / "weighted.tex").read_text(encoding="utf8")
    row = re.search(r"b_1\^2\+b_2\^2=\s*\\frac\{(\d+)\}\{(\d+)\}", text)
    require(row and Fraction(int(row[1]), int(row[2])) == sum(norm),
            "weighted squared norm")
    scale = int((text_folder / "weighted.txt").read_text("ascii").splitlines()[0].split()[1])
    require(f"a_*={scale}$" in text.replace(r"\,", ""), "weighted scale")


if __name__ == "__main__":
    import weighted as weight_checker
    data = HERE.parent / "data"
    check(data, facets.verify(data), layers.load(data / "layers.txt"))
    weighted(data, weight_checker.verify(data)[0])
