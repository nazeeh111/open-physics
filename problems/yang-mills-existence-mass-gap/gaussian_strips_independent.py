#!/usr/bin/env python3
"""Independent exact controls for the Gaussian strip argument.

Run with python3 gaussian_strips_independent.py. Uses only the standard
library. A discrete rotation law tests the repeated-edge algebra. The
S3 tests use finite positive convolution kernels and the actual gauge
projections. These controls do not assert Lie-group asymptotics.
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import prod


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


def multiply(a, b):
    cols = tuple(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def scale(a, c):
    return [[c * x for x in row] for row in a]


def inverse(a):
    n = len(a)
    table = [[F(x) for x in row + other] for row, other in zip(a, identity(n))]
    for i in range(n):
        pivot = next(j for j in range(i, n) if table[j][i])
        table[i], table[pivot] = table[pivot], table[i]
        row = [x / table[i][i] for x in table[i]]
        table[i] = row
        for j in range(n):
            if j != i:
                table[j] = [x - table[j][i] * y for x, y in zip(table[j], row)]
    result = [row[n:] for row in table]
    check(multiply(a, result) == identity(n), "tensor inverse")
    return result


def tensor(a, m):
    indices = list(product(range(2), repeat=m))
    return [
        [prod(a[i][j] for i, j in zip(row, col)) for col in indices] for row in indices
    ]


def repeated_edge():
    # Test the word A B A^t B A. Both edges occur repeatedly.
    turns = [(30, identity(2)), (1, [[0, -1], [1, 0]]), (1, [[0, 1], [-1, 0]])]

    def average(values):
        return [
            [
                sum(F(w, 32) * v[i][j] for w, v in values)
                for j in range(len(values[0][1]))
            ]
            for i in range(len(values[0][1]))
        ]

    def all_powers(y, m):
        moment = average([(w, tensor(turn, m)) for w, turn in turns])
        observed = average([(w, tensor(multiply(y, turn), m)) for w, turn in turns])
        unbiased = multiply(observed, inverse(moment))
        check(unbiased == tensor(y, m), "joint tensor correction")
        return unbiased, scale(observed, F(16, 15) ** m)

    def contract(a, b):
        return [
            [
                sum(
                    a[4 * i + 2 * n + o][4 * k + 2 * l + j] * b[2 * k + n][2 * l + o]
                    for k, l, n, o in product(range(2), repeat=4)
                )
                for j in range(2)
            ]
            for i in range(2)
        ]

    x = [[F(3, 5), -F(4, 5)], [F(4, 5), F(3, 5)]]
    y = [[1, 0], [0, -1]]
    expected = multiply(multiply(multiply(multiply(x, y), list(zip(*x))), y), x)
    a, a_naive = all_powers(x, 3)
    b, b_naive = all_powers(y, 2)
    check(contract(a, b) == expected, "mixed orientation")
    naive = contract(a_naive, b_naive)
    check(naive != expected, "naive independent-occurrence control")
    return expected[0][0], naive[0][0]


def group_checks():
    # For permutations the Frobenius pairing is the fraction of equal images.
    group = list(permutations(range(3)))

    def mul(g, h):
        return tuple(g[i] for i in h)

    def inv(g):
        return tuple(g.index(i) for i in range(3))

    def conjugate(g, h):
        return mul(mul(g, h), inv(g))

    def fixed(g):
        return sum(i == x for i, x in enumerate(g))

    def equal(g, h):
        return sum(i == j for i, j in zip(g, h))

    def weights(k):
        return [[k ** equal(g, h) for h in group] for g in group]

    t = weights(2)
    q = weights(3)
    zt, zq = sum(t[0]), sum(q[0])
    # One-vertex loop with a nonconstant gauge-invariant slice weight.
    masses = [1 + fixed(g) for g in group]
    diagonal = sum(t[i][i] * m * m for i, m in enumerate(masses))
    direct = sum(
        F(masses[i] ** 2 * 2 ** equal(x, conjugate(g, x)), 6)
        for i, x in enumerate(group)
        for g in group
    )
    projection = [
        [
            int(fixed(g) == fixed(h)) * F(1, sum(fixed(f) == fixed(g) for f in group))
            for h in group
        ]
        for g in group
    ]
    kernel = [[masses[i] * masses[j] * t[i][j] for j in range(6)] for i in range(6)]
    check(trace(multiply(kernel, projection)) == direct, "one-step projected trace")
    check(direct < diagonal, "one-step unprojected control")
    # Open edge between two vertices. Joint orientation is a second open edge.
    indices = list(product(range(6), repeat=2))
    labels = [equal(group[x], group[z]) for x, z in indices]
    p = [[36 // labels.count(v) if v == w else 0 for w in labels] for v in labels]
    check(multiply(p, p) == scale(p, 36), "gauge projection")
    marked = []
    simple = []
    q2 = multiply(q, q)
    for x, z in indices:
        row = []
        plain = []
        for y, w in indices:
            # The auxiliary mean matrix acts on the two-dimensional
            # standard subspace by a scalar lambda. Choose tilt strength
            # 3 log(2) lambda^(2j+1) to keep every kernel entry rational.
            row.append(
                t[x][y]
                * sum(
                    q[z][k]
                    * q[k][w]
                    * 2 ** (3 + equal(group[k], group[x]) - equal(group[k], group[y]))
                    for k in range(6)
                )
            )
            plain.append(t[x][y] * q2[z][w])
        marked.append(row)
        simple.append(plain)
    projected = multiply(p, marked)
    check(projected == multiply(marked, p), "joint action commutation")
    check(multiply(p, simple) == multiply(simple, p), "unmarked commutation")
    s_power = identity(36)
    ps_power = identity(36)
    u_power = identity(36)
    aux = identity(6)
    tested = 0
    for n in range(1, 8):
        s_power = multiply(s_power, marked)
        ps_power = multiply(ps_power, projected)
        u_power = multiply(u_power, simple)
        aux = multiply(aux, q2)
        # The complementary open-edge transfer and constant orientation
        # projection together have every entry 1/36.
        check(
            sum(map(sum, ps_power)) == 36**n * sum(map(sum, s_power)),
            "inserting joint projections on open segments",
        )
        if n >= 2:
            projected_trace = F(trace(multiply(p, u_power)), 36 * (zt * zq**2) ** n)
            bound = F(6 * max(map(max, aux)), zq ** (2 * n))
            full_trace = F(trace(u_power), (zt * zq**2) ** n)
            check(1 <= projected_trace <= bound, "orientation contraction")
            check(projected_trace < full_trace, "trace without gauge averaging")
            check(
                trace(ps_power) != 36**n * trace(s_power), "full wrap needs splitting"
            )
            tested += 1
    return direct, diagonal, tested


if __name__ == "__main__":
    print("corrected and naive repeated-edge entries", repeated_edge())
    print("projected and raw one-step traces, periods checked", group_checks())
