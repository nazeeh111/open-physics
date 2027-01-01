"""Enumerate the physical repetition channels and test their Fisher forms.

Run with python3 -I -B test_fisher.py. Every calculation uses exact fractions.
A finite prior grid exercises the formulas. The proof for every prior is in
the manuscript.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


def parameters(t, m):
    p, r = (1-t)/2, (1+t)/2
    w = p**m + r**m
    eps, theta, beta = p**m/w, r**m/w, (t/r)**m
    A = 1-4*eps*theta*(1-beta**2*theta)/(1-beta**2*theta**2)
    a = w*theta*beta**2
    b = w*A + ((1-w)*t*t if m == 3 else 0)
    return w, eps, beta, a, b


def observed_channel(t, m):
    """Index a symbol (x,z) by 2*x+z. Return one row per observed output."""
    probs = ((1+3*t)/4,) + ((1-t)/4,)*3
    laws = defaultdict(lambda: [Q(0)]*4)
    for errors in product(range(4), repeat=m):
        x = [v//2 for v in errors]
        z = sum(v % 2 for v in errors) % 2
        syndrome = tuple(v ^ x[0] for v in x[1:])
        bit = x[0] if m == 2 else int(sum(x) >= 2)
        laws[syndrome][2*bit+z] += prod(probs[v] for v in errors)

    w, eps, beta, _, _ = parameters(t, m)
    for syndrome, row in laws.items():
        if any(syndrome):
            d = t if m == 3 else Q(0)
            expected = [sum(row)*(1+(-1)**(i//2)*d)/4 for i in range(4)]
        else:
            expected = [w*(1-eps)*(1+beta)/2, w*(1-eps)*(1-beta)/2,
                        w*eps/2, w*eps/2]
        check(row == expected, ("effective channel", m, syndrome))
    check(sum(map(sum, laws.values())) == 1, "channel normalization")
    return [tuple(row[i ^ y] for i in range(4)) for row in laws.values() for y in range(4)]


def positive_semidefinite(M):
    """All principal minors of a symmetric 3-by-3 matrix must be nonnegative."""
    for i in range(3):
        if M[i][i] < 0:
            return False
        for j in range(i):
            if M[i][i]*M[j][j] < M[i][j]**2:
                return False
    determinant = sum(
        M[0][i] * (M[1][(i+1) % 3]*M[2][(i+2) % 3]
                   - M[1][(i+2) % 3]*M[2][(i+1) % 3])
        for i in range(3)
    )
    return determinant >= 0


def check_grid(t, m, denominator=12):
    # The comparison is b F_X + a F_{Z|X} - F_Y.
    # Rewrite the first two terms as a F_{XZ} + (b-a) F_X.
    _, _, _, a, b = parameters(t, m)
    terms = [(-1, row) for row in observed_channel(t, m)]
    for i in range(4):
        terms.append((a, tuple(int(i == j) for j in range(4))))
    for i in range(2):
        terms.append((b-a, tuple(int(i == j//2) for j in range(4))))

    count = 0
    for cuts in combinations(range(1, denominator), 3):
        endpoints = (0,) + cuts + (denominator,)
        prior = [Q(y-x, denominator) for x, y in zip(endpoints, endpoints[1:])]
        matrix = [[Q(0)]*3 for _ in range(3)]
        for weight, row in terms:
            rate = weight/sum(x*y for x, y in zip(prior, row))
            # Coordinates on the simplex tangent space are e_i - e_3.
            v = [x-row[3] for x in row[:3]]
            for i in range(3):
                for j in range(3):
                    matrix[i][j] += rate*v[i]*v[j]
        check(positive_semidefinite(matrix), (t, m, prior, matrix))
        count += 1
    return count


if __name__ == "__main__":
    for t in (Q(10127, 15000), Q(351, 500)):
        for m in (2, 3):
            count = check_grid(t, m)
            check(count == 165, "prior count")
            print(f"t={t}    m={m}    {count} exact Fisher comparisons passed")
