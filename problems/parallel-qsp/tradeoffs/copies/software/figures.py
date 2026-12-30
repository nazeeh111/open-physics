"""Rebuild the plotted polylines and the numerical control table.

Use --emit to write on stdout. The default mode verifies the TeX inputs
in the present project or unpacked archive. Standard library arithmetic.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path

from curvature import variance
from envelope_examples import inputs, pair
from envelope_read import check, read, verify
from row_estimate import response
from row_lower import WEIGHTS, point
from row_mass import C, target


def rounded(value, places=5):
    scale = 10**places
    i = (2 * value.numerator * scale + value.denominator) // (2 * value.denominator)
    sign = "-" if i < 0 else ""
    return f"{sign}{abs(i) // scale}.{abs(i) % scale:0{places}d}"


def slope(x):
    return C * x**123 * (1 - x**2) ** 3 * (124 - 132 * x**2)


def risk(x):
    return x * (1 - x) * (slope(x) - slope(1 - x)) ** 2


def path(name, coords):
    cells = [f"({rounded(a)},{rounded(b)})" for a, b in coords]
    lines = [" ".join(cells[i : i + 5]) for i in range(0, len(cells), 5)]
    return "\\def\\" + name + "{%" + "\n" + "\n".join(lines) + "%\n}\n"


def plots():
    xx = [Q(9, 10) + Q(i, 2400) for i in range(241)]

    def xaxis(x):
        return (x - Q(9, 10)) * 62

    yy = variance()[0]
    high = 1 - sum(yy) / 2
    entries = [
        path("cpResponse", [(xaxis(x), Q(37, 10) * target(x)) for x in xx]),
        path("cpRisk", [(xaxis(x), Q(37, 500) * risk(x)) for x in xx]),
        path(
            "cpStates",
            [(xaxis(point(i)), Q(37, 10) * target(point(i))) for i, w in enumerate(WEIGHTS)],
        ),
        path("cpHard", [(xaxis(high), Q(37, 500) * risk(high))]),
    ]
    bias = [Q(i, 500) for i in range(100, 401)]
    entries.append(
        path("cpShrink", [(10 * (v - Q(1, 5)), 1000 * (response(v) - v)) for v in bias])
    )
    entries.append(
        path(
            "cpPrior",
            [
                (10 * (target(point(i)) - Q(1, 5)), Q(w, 300000000))
                for i, w in enumerate(WEIGHTS)
            ],
        )
    )
    return "".join(entries)


def table(root):
    items = dict(inputs())
    content = []
    for title, name in (
        ("Mixed", "mixed"),
        ("Odd", "odd"),
        ("Boundary", "boundary"),
        ("$(2,2)$", "beta-2-2"),
        ("$(4,8)$", "beta-4-8"),
        ("$(4,16)$", "beta-4-16"),
        ("$(8,8)$", "beta-8-8"),
        ("$(16,4)$", "beta-16-4"),
        ("$(2,32)$", "beta-2-32"),
    ):
        result = verify(items[name], read(root / "cases" / "envelope" / (name + ".json")), 48)
        data = [title, str(result["degree"])]
        for key in ("peak", "variance", "ratio_to_degree"):
            l, u = pair(result[key])
            digits = 10 if l < Q(1, 1000) else 6
            check(rounded(l, digits) == rounded(u, digits), key)
            data.append(rounded(l, digits))
        content.append(" & ".join(data) + r"\\")
    return "\\def\\copytable{%\n" + "\n".join(content) + "%\n}\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--emit", choices=["plot-data", "table-data"])
    args = parser.parse_args()
    here = Path(__file__).resolve().parent.parent
    tex = here.parent if here.name == "anc" else here
    for key, data in [("plot-data", plots()), ("table-data", table(here))]:
        if args.emit:
            if args.emit == key:
                print(data, end="")
        else:
            check((tex / (key + ".tex")).read_text() == data, key)
            print(key, "matches TeX", len(data), "characters")


if __name__ == "__main__":
    main()
