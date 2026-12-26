"""Check the affine corner tests by eliminating the full five by five integer matrices."""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from read_tiles import load_inputs, check

D = 10**11


def positive(matrix):
    """Fraction-free elimination in the original row order without pivoting."""
    prev = 1
    while matrix:
        pivot = matrix[0][0]
        if pivot <= 0:
            return False
        out = []
        for row in matrix[1:]:
            new = []
            for a, b in zip(row[1:], matrix[0][1:]):
                v, rem = divmod(pivot*a - row[0]*b, prev)
                check(not rem, "inexact pivot")
                new.append(v)
            out.append(new)
        matrix = out
        prev = pivot
    return True


def trials(k, p):
    if k == "B":
        yield p[0], p[6:23]
        yield 2*D-p[0], p[30:47]
    if k == "T":
        yield D, p[4:19]
    if k == "U":
        yield 2*D-p[0], p[23:39]


def make(h, v, s):
    j, l = v[:3], v[3:6]
    a, b, c, d, e, f = [44*(x+s*y) for x, y in zip(v[6:12], v[12:]+[0]*6)]
    j0, j1, j2 = [44*t for t in j]
    l0, l1, l2 = [44*t for t in l]
    return [
        [a, b, c, j0, l0],
        [b, d, e, j1, l1],
        [c, e, f, j2, l2],
        [j0, j1, j2, 180*h, -180*s*h],
        [l0, l1, l2, -180*s*h, 675*h],
    ]


def main(folder):
    check(not positive([[1, 2], [2, 4]]), "singular control")
    check(not positive([[1, -2], [-2, 3]]), "negative control")
    check(positive([[1, 2], [2, 5]]), "positive control")
    counts = Counter()
    nonnegative = Counter()
    for tag, g in load_inputs(folder):
        k = tag[0]
        width = dict(B=54, U=47, T=24)[k]
        signs = dict(B=(2, 3, 4, 5), U=(3, 4, 6, 7), T=(1, 2, 3))[k]
        for idx, (_, vertices) in enumerate(g["rectangles"], 1):
            for corner, whole in enumerate(vertices):
                p = whole[-width:]
                check(k == "T" or 0 < p[0] < 2*D, "trial weight")
                check(all(p[i] >= 0 for i in signs), "negative multiplier")
                nonnegative[k] += len(signs)
                for h, vector in trials(k, p):
                    for s in [-1, 1]:
                        M = make(h, vector, s)
                        check(positive(M), f"{tag} {idx} {corner} {s}")
                        counts[k] += 1
                        if counts[k] == 1:
                            M[0][0] = -1
                            check(not positive(M), f"altered {tag}")
    check(counts == Counter(B=15872, T=2240, U=3848), "signed counts")
    for k in "BTU":
        print(k, counts[k], "positive definite signed blocks,", nonnegative[k], "nonnegative multipliers")
    print("Checked", sum(counts.values()), "signed blocks,", sum(nonnegative.values()), "multipliers")
    print("The nonlinear forward unrestricted block is excluded.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tiles", type=Path)
    main(parser.parse_args().tiles)
