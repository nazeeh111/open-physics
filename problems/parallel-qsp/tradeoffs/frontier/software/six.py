"""Exact six-root example for the paper. Run python3 -BSO six.py.

All numbers are rational. Each factor's squared modulus is a product
t^(2a) (1-t)^(2b) (t*t-t+1/2)^m. The maxima below use the stationary
point in u=t(1-t) or an endpoint dominating every factor in that group.
"""

from fractions import Fraction as Q
from itertools import permutations
from math import prod


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def multiply(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return tuple(c)


def polynomial(roots):
    coeff = (Q(1),)
    for label in roots:
        term = (
            (0, 0, 1) if label == 0 else (1, -2, 1) if label == 1 else (Q(1, 2), -1, 1)
        )
        coeff = multiply(coeff, term)
    return coeff


def squared_norm(roots):
    a, b = int(0 in roots), int(1 in roots)
    m = len(roots) - a - b
    if not a * b:
        return Q(1, 2) ** m
    # d/du [u^2(1/2-u)^m] has the sign of 1-(m+2)u
    # on the open physical interval 0<u<1/4.
    u = min(Q(1, 4), Q(1, m + 2))
    return u * u * (Q(1, 2) - u) ** m


def replay():
    full = tuple(range(6))
    target = polynomial(full)
    require(squared_norm(full) == Q(1, 54**2), "normalization")
    expected = {
        1: {True: Q(1)},
        2: {True: Q(729, 128), False: Q(729, 4)},
        3: {True: Q(729, 64), False: Q(729, 4)},
        6: {False: Q(729, 4)},
    }
    for k, answers in expected.items():
        q = 6 // k
        seen = set()
        rows = {}
        for labels in permutations(full):
            groups = tuple(
                sorted(tuple(sorted(labels[j : j + q])) for j in range(0, 6, q))
            )
            if groups in seen:
                continue
            seen.add(groups)
            coeff = (Q(1),)
            for g in groups:
                coeff = multiply(coeff, polynomial(g))
            require(coeff == target, "squared product identity")
            same = any(0 in g and 1 in g for g in groups)
            val = prod(squared_norm(g) for g in groups) / squared_norm(full)
            require(answers[same] == val, "squared factorization cost")
            rows[same] = val
        require(rows == answers, "missing class")
        print(
            "width",
            k,
            "local degree",
            q,
            "partitions",
            len(seen),
            "best K^2",
            min(rows.values()),
        )


if __name__ == "__main__":
    replay()
