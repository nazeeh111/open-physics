"""Independent rational replay for the two four-dimensional examples.

This file imports neither the search nor the cubic field implementation.
It checks the Schur complement of the price block and evaluates the primal
over a completed row Gram matrix.
"""

from fractions import Fraction as Q
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parent
D = range(4)


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def table(a):
    check(len(a) == 4 and all(len(r) == 4 for r in a), "table dimension")
    return [[Q(x) for x in line] for line in a]


def square(f):
    return [[f(i, j) for j in D] for i in D]


def positive(a):
    """Require strict positivity, eliminating the last coordinate first."""
    b = [r.copy() for r in a]
    while b:
        check(b == [list(c) for c in zip(*b)], "non-symmetric")
        pivot = b[-1][-1]
        check(pivot > 0, "nonpositive pivot")
        b = [[x-r[-1]*y/pivot for x, y in zip(r[:-1], b[-1][:-1])]
             for r in b[:-1]]


def solve(a, b):
    """Solve aX=b with positive leading pivots."""
    aug = [a[i]+b[i] for i in D]
    for i in D:
        scale = aug[i][i]
        check(scale > 0, "pivot")
        aug[i] = [x/scale for x in aug[i]]
        for j in D:
            if i != j:
                c = aug[j][i]
                aug[j] = [x-c*y for x, y in zip(aug[j], aug[i])]
    return [row[4:] for row in aug]


def verify(name, expected_low, expected_high, expected_margin):
    data = json.loads((ROOT / (name+".json")).read_text())
    cert = json.loads((ROOT / (name+"-check.json")).read_text())
    u = table(data["U"])
    x, z = table(data["X0"]), table(data["X1"])
    check(all(x[i][j] == z[i][j] == 0 for i in D for j in D if i != j), "diagonal")
    a, b = [x[i][i] for i in D], [z[i][i] for i in D]
    check(all(a[i]*b[i] == 0 for i in D), "disjoint support")
    check(all(sum(u[k][i]*u[k][j] for k in D) == int(i == j)
              for i in D for j in D), "orthogonality")
    n = 2*sum(a[i]**2+b[i]**2 for i in D)
    m = sum((a[i]*a[j]+b[i]*b[j])*u[i][j]**2 +
            2*a[i]*b[j]*u[i][j]*u[j][i] for i in D for j in D)

    def diag_plus(c):
        return square(lambda i, j: c[i]*int(i == j)+sum(c[k]*u[k][i]*u[k][j] for k in D))

    h = [diag_plus(a), square(lambda i, j: a[i]*u[i][j]+b[j]*u[j][i]),
         square(lambda i, j: a[j]*u[j][i]+b[i]*u[i][j]), diag_plus(b)]
    p = table(cert["price"])
    positive(p)
    q = [solve(p, r) for r in h]
    positive(square(lambda i, j: int(i == j)-sum(
        h[k][l][i]*q[k][l][j] for k in D for l in D)))
    high = sum(p[i][i] for i in D)

    w = [table(a0) for a0 in cert["rows"]]
    check(len(w) == 4, "row blocks")
    residual = square(lambda i, j: int(i == j)-
                      sum(w[k][l][i]*w[k][l][j] for k in D for l in D))
    positive(residual)
    labels = [(i, j) for i in D for j in D]
    gram = [[sum(w[i][k][j]*w[l][k][m] for k in D)+
             int(i == l)*residual[j][m]/4 for l, m in labels] for i, j in labels]
    check(all(sum(gram[4*k+i][4*k+j] for k in D) == int(i == j)
              for i in D for j in D), "partial trace")
    c = [[sum(gram[r][4*k+l]*h[k][l][i] for k, l in labels)
          for i in D] for r in range(16)]
    low = sum(c[4*k+l][j]*h[k][l][j] for k, l in labels for j in D)
    swapped = (0, 2, 1, 3)
    cross = sum(c[4*k+l][j]*c[4*swapped[k]+j][l] for k, l in labels for j in D)
    check(low >= abs(cross), "transpose pairing")
    check(Q(expected_low) <= low/n <= high/n <= Q(expected_high), "enclosure")

    def root(s):
        return s**3-2*s**2-17*s+2

    sl, sh = Q("5.19704249929008748"), Q("5.19704249929008749")
    check(root(sl) < 0 < root(sh), "root")
    # After splitting into the two transpose eigenspaces the margin
    # increases in s. Use the lower endpoint in both comparisons.
    margin = sl*n-4*m-2*(low+cross)/(sl-1)-2*(low-cross)/(sl+1)
    check(sl*n-4*m-4*high/(sl-1) > 0, "all orientations")
    check(margin/n >= Q(expected_margin), "corrected margin")
    print(name, "verified", expected_low, expected_high, "margin >=", expected_margin)


if __name__ == "__main__":
    verify("reverse", "3.7582445001", "3.7582445050", "0.4560886427")
    verify("oblique", "3.3251425052", "3.3251428279", "0.3307144790")
