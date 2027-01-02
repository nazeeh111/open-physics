"""Nonvanishing certificates for the exceptional four-label stress.

The two small matrix determinants are evaluated directly over a prime field.
Full rank of the evaluation matrix certifies that the Sylvester map has no
kernel, and therefore that the corresponding integer resultant is nonzero.
"""

from itertools import combinations, permutations
from math import prod


def determinant(matrix):
    size = len(matrix)
    total = 0
    for p in permutations(range(size)):
        flips = sum(p[i] > p[j] for i, j in combinations(range(size), 2))
        total += (-1)**flips * prod(matrix[i][p[i]] for i in range(size))
    return total


def rank(rows, prime):
    data = [[value % prime for value in row] for row in rows]
    pivots = 0
    for j in range(len(data[0])):
        k = next((i for i in range(pivots, len(data)) if data[i][j]), None)
        if k is None:
            continue
        data[pivots], data[k] = data[k], data[pivots]
        inv = pow(data[pivots][j], -1, prime)
        pivot = [(a*inv) % prime for a in data[pivots]]
        for i in range(pivots + 1, len(data)):
            factor = data[i][j]
            data[i] = [(a-factor*b) % prime for a, b in zip(data[i], pivot)]
        pivots += 1
    return pivots


def evaluate(masses, t):
    labels = range(4)
    stress = [[0]*4 for _ in labels]
    squares = [[0]*4 for _ in labels]
    for i, j in combinations(labels, 2):
        # XOR labels opposite edges by the same index.
        a = (None, 1, t, -1-t)[i ^ j]
        reciprocal = (None, t*(t+1), t+1, -t)[i ^ j]
        assert a*reciprocal == t*(t+1)
        edge = a**3 * prod(masses[k]**2 for k in labels if k not in (i, j))
        stress[i][j] = stress[j][i] = -edge
        stress[i][i] += edge
        stress[j][j] += edge
        squares[i][j] = squares[j][i] = (masses[i]*masses[j]*reciprocal)**2
    minor = determinant([row[:3] for row in stress[:3]])

    def gram(vertices):
        b, *rest = vertices
        return determinant([[squares[i][b] + squares[j][b] - squares[i][j]
                             for j in rest] for i in rest])

    return minor, [gram(v) for v in [tuple(labels), *combinations(labels, 3)]]


def check(masses, prime):
    assert prime > 21 and all(prime % k for k in range(2, prime))
    values = [evaluate(masses, t) for t in range(21)]
    ranks = []
    for j, degree in enumerate([12, 8, 8, 8, 8]):
        rows = []
        for t, (minor, grams) in enumerate(values[:9+degree]):
            rows.append([minor*t**i for i in range(degree)] +
                        [grams[j]*t**i for i in range(9)])
        ranks.append(rank(rows, prime))
    print(f"masses {masses}, prime {prime}, five ranks {ranks}")
    assert ranks == [21, 17, 17, 17, 17]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate assertions.")
    check((2, 3, 5, 7), 1009)
    check((1, 2, 3, 5), 1013)
    print("PASS. The generic tree minor shares no zero with any Gram test.")
