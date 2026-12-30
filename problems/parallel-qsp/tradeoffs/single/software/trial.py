"""Walk through the four-slot experiment on a rational two-level state.

Use the checked k=4, q=16 record. Compare all 16 eigenvector-index
words with the spectral formulas. Every equality uses rational arithmetic.
"""

from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path

import beta_check


def need(value, message):
    if not value:
        raise ArithmeticError(message)


def effect(row, t):
    a, b, c = row["powers"]
    unscaled = t**a * (1 - t) ** b * (1 + t) ** c
    value = unscaled**2 / F(*row["norm2"])
    need(0 <= value <= 1, "invalid success effect")
    return value


def word_law(rows, spectrum):
    """Use eigenvector labels, even when their eigenvalues coincide."""
    law = {(j, s): F(0) for j in (0, 1) for s in (-1, 1)}
    for ids in product(range(len(spectrum)), repeat=len(rows)):
        xs = [spectrum[i] for i in ids]
        mass = prod(xs)
        success = prod(effect(u, x) for u, x in zip(rows, xs, strict=True))
        signs = (1,) if len(set(ids)) == 1 else (-1, 1)
        for s in signs:
            law[(1, s)] += mass * success / len(signs)
            law[(0, s)] += mass * (1 - success) / len(signs)
    need(sum(law.values()) == 1 and min(law.values()) >= 0, "data law")
    return law


def show(value):
    lo, hi = beta_check.display((value, value), 10)
    return lo if lo == hi else f"[{lo}, {hi}]"


def trial(doc, report, spectrum):
    """The record is already verified. Recover its factors, payoff and variance."""
    k, q = report["k"], report["q"]
    p = F(*doc["p"])
    name = report["plan"]
    A = report["A"][0]
    pairs = doc["plans"][name]["rows"]
    rows = [u for u in pairs for _ in range(u["copies"])]
    need(len(rows) == k and sum(spectrum) == 1 and min(spectrum) >= 0, "input")
    law = word_law(rows, spectrum)

    def response(t):
        return (t ** (2 * q - 2) * (1 - t * t) / p) ** k

    for t in spectrum:
        need(response(t) == A * prod(effect(row, t) for row in rows), "identity")
    target = sum(t**k * response(t) for t in spectrum)
    purity = sum(t**k for t in spectrum)
    joint = prod(sum(t * effect(row, t) for t in spectrum) for row in rows)
    for s in (-1, 1):
        need(law[(1, s)] == (joint + s * target / A) / 2, "joint sign probability")
        need(law[(1, s)] + law[(0, s)] == (1 + s * purity) / 2, "sign marginal")
    raw = A * A * joint
    need(target**2 <= raw <= report["V"][1], "moment enclosure")
    print(name, "at", " + ".join(map(str, spectrum)))
    for row in pairs:
        i, j, h = row["powers"]
        print(
            f"  {row['copies']} copies of x^{i} (1-x)^{j} (1+x)^{h}"
            f" divided by sqrt({F(*row['norm2'])})"
        )
    print(
        "  target", show(target), "second moment", show(raw), "variance", show(raw - target**2)
    )
    for (success, sign), prob in sorted(law.items()):
        print(f"  J={success} sign={sign:+d} probability", show(prob))
    return target


def main():
    doc = beta_check.read(Path(__file__).resolve().parent.parent / "cases/k04-q016.json")
    reports = beta_check.verify(doc, dict(k=4, q=16, eta=F(1, 100), delta=F(1, 20)))
    for x in [F(31, 32), F(1, 2)]:
        values = [trial(doc, r, (x, 1 - x)) for r in reports]
        need(values[0] == values[1], "inconsistent observable")
    sample = beta_check.estimate(doc, "paired", 57000, 0)
    need(F(877227995, 10**9) <= sample <= F(877227996, 10**9), "histogram")
    print("Estimate for the hypothetical histogram", show(sample))


if __name__ == "__main__":
    main()
