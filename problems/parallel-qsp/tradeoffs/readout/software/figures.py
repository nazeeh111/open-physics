"""Recheck the printed trial counts and all graph coordinates.

The integer bounds come from finite.py. Decimal operations here serve
only to format figures. Run from the code directory, the paper directory
or anc/ in an extracted source package.
"""

from decimal import Decimal as D
from decimal import localcontext
from pathlib import Path
from re import findall

import finite

BASE = Path(__file__).resolve().parent.parent
TEX = BASE if (BASE / "readout.tex").is_file() else BASE.parent


def fmt(x):
    return f"{x:.7f}"


def values(labels):
    def line(code, data):
        return (
            "\\def\\"
            + code
            + "{"
            + " ".join("(" + fmt(x) + "," + fmt(y) + ")" for x, y in data)
            + "}"
        )

    def transform(i, soft):
        t = D(i) / 20
        v = 1 / (1 + max(t, D(0)) ** 2) if soft else 1 / max(t, D(1)) ** 2
        return D(3) + D("1.8") * t, D(".85") + D("3.5") * v

    def cutoff(i):
        r = D(i) / 10
        return D("1.25") + D("1.05") * r, D(".85") + D(".088") * (9 * r - r * r / 2)

    with localcontext() as ctx:
        ctx.prec = 60
        a = D(1).exp().sqrt() / 8
        beta = (1 - D(2).ln()) / 2
        knee = D("1.45") + 6 * beta / a
        top = D(".85") + D("8.5") * beta
        base = (D("1.45"), D(".85"))
        lines = [
            line("OrderProfile", [transform(i, True) for i in range(-20, 121)]),
            line("ChooseProfile", [transform(i, False) for i in range(-20, 121)]),
            line("Admissible", [cutoff(i) for i in range(51)]),
            line("Unrestricted", [cutoff(i) for i in range(50, 121)]),
            line("Multiple", [base, (knee, top), (D("13.45"), top)]),
            line("PairedOnly", [base, (D("13.45"), D(".85") + 17 * a)]),
            "\\def\\Knee{" + fmt(knee) + "}",
            "\\def\\CapHeight{" + fmt(top) + "}",
        ]
        points = []
        for i, (lo, hi) in enumerate(labels):
            pts = (D("3.76") - D(".67") * i, D(".9") * D(lo).log10(), D(".9") * D(hi).log10())
            points.append("/".join(map(fmt, pts)))
        lines.append("\\def\\BudgetCoordinates{" + ",".join(points) + "}")
        return "\n".join(lines) + "\n"


def calculations():
    sign = finite.certify_sign()
    return [
        (finite.lower("erased", True, (9707000, 9726742)), finite.certify_raw(finite.S)),
        (finite.lower("erased", False, (9707000, 9726742)), finite.certify_raw(finite.B)),
        (finite.lower("full", True, (9824000, 9827890)), sign),
        (finite.lower("full", False, (9560000, 9567553)), finite.certify_raw(finite.B)),
        (finite.lower("sign", False, (9824000, 9827890)), sign),
    ]


def main():
    s = (TEX / "intro.tex").read_text().replace(r"\,", "")
    rows = [(int(l), int(h)) for l, h in findall(r"& \$(\d+)\$ & \$(\d+)\$", s)]
    if rows != calculations():
        raise ArithmeticError("printed table mismatch")
    if values(rows) != (TEX / "points.tex").read_text():
        raise ArithmeticError("plot data mismatch")
    if not (rows[0][0] > 7600000 * rows[1][1] and rows[0][0] > 4600000 * rows[4][1]):
        raise ArithmeticError("budget ratios")
    print("All five bound pairs and both separation factors checked.")
    print("409 profile vertices, axis markers and budget coordinates checked.")


if __name__ == "__main__":
    main()
