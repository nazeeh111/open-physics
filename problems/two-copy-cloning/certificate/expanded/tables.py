#!/usr/bin/env python3
"""Verify the two displayed tables and, optionally, compare full run logs.

The default calculation uses the numbers printed in the paper. Supply two
transcripts (bound.py --reverse, finite.py) to check the reported totals as
well. This does not authenticate the transcripts or replace either replay.
"""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path


D = L = 10**15
K = 10**20
T = 38587276798409686860636160000
N = 32523337649474930608
Q = Fraction(2299558953600, 10**12)
DIAGONAL = (
    4599117811150727247005869062633302153754892677851235139991296,
    4599117811107059884713008233263318255930420998330539250658432,
)
PRIMARY = (
    73086705021075689623210451478582712285303539807189504,
    24061898004488611636088234725135424570856866647499776,
    2991159116157440262197629836403946344563991739626880,
    94888989317660535681880559519047798243009627988757248,
    12936817746097168477919518467419293487390819079346176,
)
FINITE = (
    73092060517558746033962451478582712285303539807189504,
    24122399634498072872183860799546294074856866647499776,
    2998493589151058444233650612023262312563991739626880,
    94905633971946951766020023725366193891009627988757248,
    12963902504256805838615097924103939119390819079346176,
)
PIVOTS = [
    (1784, 26, 4896447764, 2364881493),
    (2166, 25, 12053129749, 14741030901),
    (2362, 23, 77780854173, 30435469275),
    (578, 20, 369801661489, 524262041873),
    (520, 20, 442371069689, 297681721343),
    (74, 7, 3608738976441458, 513627272875842),
]
LABELS = ((0, 0), (0, 1), (0, 3), (1, 1), (1, 2))


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def evaluate(totals):
    require(len(totals) == 5 and min(totals) >= 0, "five sums")
    rates = []
    for a in (Fraction(7, 32), Fraction(1, 4)):
        b = Fraction(1, 2)-a
        weights = [a, (a+b)/4, a/4, b, b/2]
        r = sum(x*t for x, t in zip(totals, weights, strict=True))
        rates.append((DIAGONAL[0]*a+DIAGONAL[1]*b+r)/(D*L)**2)
    price = max(rates)
    require(Q-price > Fraction(3, 10**10), "printed price margin")
    return price


def transcript(path, finite):
    lines = path.read_text(encoding="utf8").splitlines()

    def one(*terms):
        line = " ".join(map(str, terms))
        require(lines.count(line) == 1, "expected one occurrence of "+line)

    require(not any("Assuming" in line or "Traceback" in line for line in lines),
            "assumption or incomplete run")
    one("Scale", D, "input cost", T, "margin", D**2-4*T)
    one("Signed ledger", "8c7f77c45ac833b1625d448d682640ba2d20ded112a45e1aecfaa52a82be6e7e",
        640017, 503802)
    if finite:
        one("Finite pivots", 321757)
        one("Finite diagonal", *DIAGONAL)
        one("Finite residual", sum(FINITE), "slope multiplier", N)
        one("Finite classes", list(zip(LABELS, map(Fraction, FINITE), strict=True)))
        one("Comparison", evaluate(FINITE))
        one("Independent strict upper bound", Q/4)
    else:
        one("Regenerated all coefficients from the integer factors.")
        one("Signed diagonal totals", -3654585957075072081490944, 3913597552267754637967872)
        for direction in ("forward", "reverse"):
            one("Elimination in", direction, "order")
        for i, (n, h, f, r) in enumerate(PIVOTS):
            for v in [f, r]:
                one("block", i, "order", n, "rank columns", n, "shift", h, "minimum pivot", v)
        one("Projected diagonal", *DIAGONAL)
        one("Classes 00 01 03 11 12", *PRIMARY)
        one("Residual", sum(PRIMARY), "slope multiplier", N)
        one("Comparison", evaluate(PRIMARY), "slope fraction", slope())
        one("Strict upper bound", Q/4)


def slope():
    return Fraction(4*T, D**2) + Fraction(9*N, 32*K)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--logs", type=Path, nargs=2, metavar=("PRIMARY", "FINITE"))
    a = p.parse_args()
    require(Fraction(5197, 1000) <= 4*(Q-1) and Q < Fraction(23013, 10000), "trial")
    require(slope() < Fraction(246, 1000), "printed slope margin")
    for label, table in [("Derivative", PRIMARY), ("Finite", FINITE)]:
        print(label, "gap in the comparison", Q-evaluate(table))
    print("Combined slope", slope())
    print("Trial score", Q/4)
    if a.logs:
        for path, finite in zip(a.logs, (False, True), strict=True):
            transcript(path, finite)
        print("Both transcripts agree with the displayed data.")
    else:
        print("Checked the displayed totals only.")


if __name__ == "__main__":
    main()
