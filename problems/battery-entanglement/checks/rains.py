"""Exact rational witnesses for the two five-direction gaps.

The matrix check constructs actual ground and partial-transpose operators.
The rational calculations use only fractions and independently enumerated
sign characters. No numerical optimization package is needed.
"""

from fractions import Fraction as F
from itertools import product
from math import prod

import numpy as np
from clock import near
from cost import require
from states import partial_transpose, setup


def walsh(rows):
    n = len(rows[0])
    result = []
    for x in rows:
        row = []
        for y in rows:
            signs = [a * b for a, b in zip(x, y)]
            # Product of the complex factors evaluated with Gaussian integers.
            real, imag = 1, 0
            for sign in signs:
                real, imag = real - sign * imag, imag + sign * real
            total = sum(
                (-1) ** (mask.bit_count() * (mask.bit_count() - 1) // 2)
                * prod(signs[j] for j in range(n) if (mask >> j) & 1)
                for mask in range(1 << n)
            )
            require(total == real + imag, "word reversal vs complex product")
            row.append(F(total, len(rows)))
        result.append(row)
    return result


def transform(mat, vec):
    return [sum(x * y for x, y in zip(row, vec)) for row in mat]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def replay():
    signs = list(product((1, -1), repeat=4))
    mat = walsh(signs)
    for i in range(16):
        require(
            transform(mat, mat[i]) == [int(i == j) for j in range(16)], "orthogonality"
        )
    # A separability violation even with a positive partial transpose.
    p = [(1 + F(sum(x) + prod(x), 3)) / 16 for x in signs]
    require(sum(p) == 1 and min(p) == 0 and transform(mat, p) == p, "PPT coefficients")
    w = [F(4 + sum(x), 8) ** 2 for x in signs]
    require(dot(p, w) == F(23, 48) and dot(p, w) - F(15, 32) == F(1, 96), "PPT gap")

    _, _, _, B, _, S, _ = setup([4, 1, 1, 1, 1], 1.0)
    eye = np.eye(len(B))
    ground = (eye - B) / 2
    U = [S[0] @ g for g in S[1:]]
    K2 = (4 * eye + sum(U)) @ (4 * eye + sum(U)) / 64
    rho = ground @ (eye + (sum(U) + np.linalg.multi_dot(U)) / 3) / np.trace(ground)
    near(np.trace(rho), 1, "normalization")
    near(B @ rho, -rho, "ground support")
    for a in [rho, partial_transpose(rho, 32)]:
        near(a, a.conj().T, "Hermitian")
        require(np.linalg.eigvalsh(a)[0] > -1e-10, "PPT ground example")
    near(np.trace(rho @ K2), 23 / 48, "matrix witness")
    # An explicit feasible Rains comparison and an exact LP dual certificate.
    classes = [abs(1 + sum(x)) for x in signs]

    def table(x, y, z):
        return [{5: x, 3: y, 1: z}[c] for c in classes]

    q = table(F(1, 4), F(1, 12), 0)
    # Transposing a relative sign reverses the two auxiliary generators.
    out = [{5: -F(1, 6), 3: 0, 1: F(1, 12)}[abs(1 - sum(y))] for y in signs]
    require(transform(mat, q) == out, "Rains signed masses")
    require(out != table(-F(1, 6), 0, F(1, 12)), "reversed output sign control")
    require(sum(map(abs, transform(mat, q))) == 1, "Rains feasibility")
    z = table(64, 4, 1)
    scaled = dot(q, z)
    require(scaled == F(53, 3), "Rains support function")
    dual = table(64, 4, F(4, 3))
    require(min(a - b for a, b in zip(dual, z)) >= 0, "dual constraint")
    require(max(map(abs, transform(mat, dual))) == scaled, "dual optimum")
    state = [a * b / scaled for a, b in zip(q, z)]
    require(state == table(F(48, 53), F(1, 53), 0), "tilted state")
    demand = dot(state, [F(c * c, 25) for c in classes])
    require(demand == F(249, 265), "uniform odd target")
    paired = (F(64) + 4 + 2) / 4
    require(scaled / paired == F(106, 105), "uniform separation")
    print(
        "OK. Weighted PPT gain 1/96. Odd m=5 target 249/265, gap at least ln(106/105)."
    )


if __name__ == "__main__":
    replay()
