"""Test the qutrit anticommutation implication with exact linear systems.

A and B are diagonal in the coordinate and Fourier frames. T ranges
over all complex matrices commuting with A and B with T(AB+BA)=0.
Extending the linear system by TA=0 or by TB=0 must preserve its rank
in at least one case. A dimension-two example checks sensitivity.
"""

from itertools import product
from collections import Counter


def mul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c - b * d


def sub(z, w):
    return z[0] - w[0], z[1] - w[1]


zero = 0, 0


def rank(rows):
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            if row[j] == zero:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            base = pivots[j]
            row = [sub(mul(x, base[j]), mul(y, row[j])) for x, y in zip(row, base)]
    return len(pivots)


def system(a, e):
    n = len(a)
    ix = range(n)
    phase = [(1, 0), (0, 1), (-1, -1)] if n == 3 else [(1, 0), (-1, 0)]

    # The factor n in B does not affect any of the nullspaces.
    def b(i, j):
        v = [phase[(k * (i - j)) % n] for k in ix]
        return tuple(sum(e[k] * v[k][h] for k in ix) for h in range(2))

    B = [[b(i, j) for j in ix] for i in ix]
    variables = [(i, j) for i, j in product(ix, repeat=2) if a[i] == a[j]]
    constraints = []
    ta = []
    tb = []
    for i, j in product(ix, repeat=2):
        l = [B[i][p] if q == j else zero for p, q in variables]
        r = [B[q][j] if i == p else zero for p, q in variables]
        constraints.append([sub(x, y) for x, y in zip(l, r)])
        constraints.append(
            [mul((a[q] + a[j], 0), x) for (p, q), x in zip(variables, r)]
        )
        ta.append([(a[j], 0) if (p, q) == (i, j) else zero for p, q in variables])
        tb.append(r)
    base = rank(constraints)
    return (
        len(variables) - base,
        rank(constraints + ta) == base,
        rank(constraints + tb) == base,
    )


def main():
    if system((1, -1), (1, -1)) != (1, False, False):
        raise ArithmeticError("missed two-dimensional anticommuting pair")
    print("The dimension-two implication fails for the Pauli pair.")
    count = Counter()
    for a in product((-1, 0, 1), repeat=3):
        for e in product((-1, 0, 1), repeat=3):
            k, ta, tb = system(a, e)
            if not ta and not tb:
                raise ArithmeticError((a, e, k))
            count[k, ta, tb] += 1
    if sum(count.values()) != 729 or not count[9, True, True]:
        raise ArithmeticError("missing cases")
    print("729 qutrit pairs passed, including all degeneracies for scores -1,0,1")
    print("Dimension and zero-product implications", sorted(count.items()))


if __name__ == "__main__":
    main()
