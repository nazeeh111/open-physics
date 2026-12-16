"""Integer Cartan form and radial charge-budget controls for the 4-torus test."""
from fractions import Fraction as Q
from itertools import combinations, product


def basis(i, j, mode):
    a = [[0]*6 for _ in range(6)]
    if mode == 0:
        for k in (0, 3):
            a[i+k][j+k] = 1
            a[j+k][i+k] = -1
    else:
        for row, col, sign in ([(i, j, 1), (j, i, 1)] if mode == 1 else
                               [(i, i, 1), (j, j, -1)]):
            a[row][col+3] = -sign
            a[col+3][row] = sign
    return tuple(tuple(r) for r in a)


def bracket(a, b):
    return tuple(tuple(sum(a[i][k]*b[k][j]-b[i][k]*a[k][j] for k in range(6))
                       for j in range(6)) for i in range(6))


def dot4(a, b):
    return sum(x*y for u, v in zip(a, b) for x, y in zip(u, v))


matrices = [basis(a, b, kind) for a, b in combinations(range(3), 2)
            for kind in (0, 1)] + [basis(0, 1, 2), basis(1, 2, 2)]
m = range(len(matrices))
comm = {(i, j): bracket(matrices[i], matrices[j]) for i, j in product(m, repeat=2)}
cartan = {(i, j, k): dot4(comm[i, j], matrices[k]) for i, j, k in product(m, repeat=3)}
for i, j, k in product(m, repeat=3):
    assert cartan[i, j, k] == cartan[j, k, i] == -cartan[i, k, j]
    if i == j:
        assert cartan[i, j, k] == 0
for i, j, k in ((0, 1, 6), (1, 6, 0), (6, 0, 1)):
    assert cartan[i, j, k] == 8
    assert comm[i, j] == tuple(tuple(2*x for x in row) for row in matrices[k])
wrong = 0
for i, j, k, l in combinations(m, 4):
    a = dot4(comm[i, j], comm[k, l])
    b = dot4(comm[i, k], comm[j, l])
    c = dot4(comm[i, l], comm[j, k])
    assert a-b+c == 0
    wrong += a+b+c != 0
assert wrong > 0

# The ratio for one growing radius controls the ratio for their sum.
annuli = 0
for total in range(1, 45):
    for radius in range(1, total+1):
        for delta in (Q(1, 3), Q(1), Q(7, 4), Q(11)):
            assert 1+delta/radius >= 1+delta/total
            annuli += 1
print("512 alternating components, 70 Cartan closures,", wrong,
      "incorrect signs detected, 3 embedded brackets,", annuli, "annular comparisons")
