"""A limit of the fixed coefficients. This does not give a game strategy."""

from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import readouts as r


def enclose(z):
    x, y = Q(r.LOW, r.DEN), Q(r.HIGH, r.DEN)
    a, b, c = z.a, z.b, z.c
    lo = (a + min(b * x, b * y) + min(c * x * x, c * y * y)) / z.d
    hi = (a + max(b * x, b * y) + max(c * x * x, c * y * y)) / z.d
    d = 10**16
    return int(lo * d // 1), int(hi * d // 1) + 1


def limit(text):
    _, same, different = r.records(text)
    for mode, table in enumerate((same, different)):
        v = r.edge_data(table, mode)

        def determinant(u):
            # The active 4 by 4 comparison (17) at U = 1.
            mat = list(r.matrices(v, r.ONE / 8, u))[3]
            return r.leading(mat, 4)

        left = determinant(r.ONE / 8)
        right = determinant(r.ONE / 4)
        r.require(left.sign() > 0 and right.sign() < 0, "determinants")
        a, b = enclose(right)
        r.require(a < b < 0, "strict negative interval")
        r.require(
            (right * 10**16 - a).sign() >= 0 and (b - right * 10**16).sign() > 0,
            "interval",
        )
        name = ["Same player", "Different players"][mode]
        print(name, "at u = 1/4. Determinant in", (a, b), "times 10^-16.")


if __name__ == "__main__":
    limit((Path(__file__).resolve().parents[1] / "paper" / "readouts.tex").read_text())
