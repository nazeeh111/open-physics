"""Reassemble the support identities on rectangular integral examples.

The tests run in the problem directory with python3 -IB checks/test_supports.py.
The quantified argument is in the paper.
"""

import json
import unittest
from copy import deepcopy
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path

HERE = Path(__file__).resolve().parent
main = run_path(str(HERE / "supports.py"))
second = run_path(str(HERE / "supports_cross.py"))
data = main["load"]()
data["mixed"] = json.loads((HERE / "overlap.json").read_bytes())
mode_key = {"P": "binary", "S": "binary", "D": "four", "M": "mixed"}
V = main["V"]
C = second["CROSS"]
I = range(4)
dot = main["dot"]
left_dim, right_dim = 2, 3


def twice_orthogonal(Z):
    def rows(Y):
        return all(
            dot(x, y) == 0 for i, j in product(I, I) if i < j for x, y in product(Y[i], Y[j])
        )

    return rows(Z) and rows([list(zip(*a)) for a in Z])


def householder(n, rng):
    u = [rng.choice([-3, -2, 1, 2, 5]) for _ in range(n)]
    d = dot(u, u)
    return [[d * (i == j) - 2 * a * b for j, b in enumerate(u)] for i, a in enumerate(u)]


def make(case):
    rng = Random({"P": 133, "D": 101, "M": 326}[case])
    m = 4 * left_dim
    n = 4 * right_dim
    A, B = householder(m, rng), householder(n, rng)
    Z = [[[0] * n for _ in range(m)] for _ in range(8)]

    def put(i, x, y, c):
        for a, b in product(range(m), range(n)):
            Z[i][a][b] += c * x[a] * y[b]

    for i in range(m):
        put(i % 4, A[i], B[i], 2 * i - 5)
    Q = householder(n, rng)
    left = None

    def embed(i, v, n=m):
        return [v[k % 4] if k // 4 == i else 0 for k in range(n)]

    if case == "P":
        # The first private row is in P. The second is in S.
        a = [embed(0, v) for v in (V[4], [0, 1, 0, 0], [0, 0, 0, 1])]
        a += [embed(1, v) for v in main["EYE"]]
        b = [embed(0, V[5])]
    elif case == "M":
        left = [
            [u[r // 2] if r % 2 else 0 for r in range(m)] for u in householder(m // 2, rng)
        ]
        a = [embed(0, V[4]), embed(1, V[4]), *left[:2]]
        b = [embed(0, V[5]), embed(1, V[5]), *left[2:]]
    else:
        assert case == "D"
        for l in range(2):
            for j, v in enumerate((V[4], [0, 1, 0, 0], V[5])):
                for h in range(3):
                    w = [0, 1, 0, 0] if j < 2 and h == 0 else V[4 + int(j == 2)]
                    put(4 + int(j == 2), embed(l, v), embed(h, w, n), 2 * l - h + 3 * j)
            w = [0, 0, 0, 1]
            put(6 + l, embed(l, w), embed(1 + l, w, n), 2 - l)
        return Z, [], None
    for i, L in enumerate((a, b)):
        for x in L:
            for y in Q[6 * i : 6 * (i + 1)]:
                put(4 + i, x, y, rng.randrange(-3, 4))
    return Z, [Q[:6], Q[6:]], None if left is None else [left[:2], left[2:]]


def quad(H, v):
    assert len(v) == len(H)
    return sum(x * dot(row, v) for x, row in zip(v, H) if x)


def array_test(case):
    z = -1
    Z, Q, L = make(case)
    assert twice_orthogonal(Z[:4]) and twice_orthogonal(Z[4:])
    spec = data[mode_key[case]]
    matrices = {
        m: main["assembly"](m, spec, z) for m in (case, "S") if m == case or case == "P"
    }
    R, C0 = spec["variable"]
    t = C0 + z
    norm = r = g = cost = aux = 0
    for l, h in product(range(left_dim), range(right_dim)):
        M = [[[T[4 * l + i][4 * h + j] for j in I] for i in I] for T in Z]
        norm += sum(dot(row, row) for A in M for row in A)
        r += sum(
            C[i][j] * dot(x, y) for i, j in product(I, I) for x, y in zip(M[i], M[j + 4])
        )
        a = [sum(v[i] * w[i][j] for w, v in zip(M, V) for i in I) for j in I]
        b = [sum(v[i] * w[j][i] for w, v in zip(M, V) for i in I) for j in I]
        g += dot(a, a) + dot(b, b)
        mode = "S" if case == "P" and l else case
        coords = main["coordinates"](mode)
        col = []
        for i, u, v in coords:
            value = sum(a * dot(row, v) for a, row in zip(u, M[i]))
            d = dot(u, u) * dot(v, v)
            assert value % d == 0
            col.append(value // d)
        restored = [[[0] * 4 for _ in I] for _ in range(8)]
        for c, (i, u, v) in zip(col, coords):
            for p, q in product(I, I):
                restored[i][p][q] += c * u[p] * v[q]
        assert M == restored
        cost += quad(matrices[mode][0], col)
    direct = int(spec["denominator"]) * (
        16 * R**2 * norm - 32 * R * t * r - (2 * R**2 - R * t - t**2) * g
    )
    for flip, projs in enumerate((Q, L)):
        if not projs:
            continue
        m, n = (right_dim, left_dim) if flip else (left_dim, right_dim)
        T = [list(zip(*x)) for x in Z] if flip else Z
        maps = (
            (second["LEFT_MAPS"] if flip else second["RIGHT_MAPS"])
            if case == "M"
            else [second["RIGHT_MAPS"][i] for i in [0, 2, 3]]
        )
        for flag, probes in enumerate(projs):
            for u in probes:
                # Use an orthogonal (unnormalized) basis of the chosen support.
                def pull(f):
                    v = [0] * (4 * n)
                    for h, j in product(range(n), I):
                        k = f[j]
                        if k:
                            v[4 * h + abs(k) - 1] += (1 if k > 0 else -1) * u[4 * h + j]
                    return v

                for l in range(m):
                    mode = "S" if case == "P" and l else case
                    col = []
                    for f in maps:
                        v = pull(f)
                        col.extend(dot(row, v) for X in T[:4] for row in X[4 * l : 4 * l + 4])
                    y = [dot(row, u) for row in T[4 + flag][4 * l : 4 * l + 4]]
                    if mode == "S":
                        if not flag:
                            col += y
                    elif flip:
                        col += y
                    else:
                        col.append(y[0])
                        if case == "M" or not flag:
                            col.extend([y[1], y[3]])
                    k = quad(matrices[mode][1 + flag + 2 * flip], col)
                    assert k >= 0
                    aux += k
        assert all(
            dot(q, q) == dot(projs[0][0], projs[0][0]) for group in projs for q in group
        )
        d = dot(projs[0][0], projs[0][0])
        assert aux % d == 0
        cost += aux // d
        aux = 0
    assert cost == direct > 0, (case, cost, direct)
    return direct


class SupportTests(unittest.TestCase):
    def test_rectangular(self):
        for m in ("D", "P", "M"):
            with self.subTest(m=m):
                self.assertGreater(array_test(m), 0)

    def test_same_forms(self):
        for m, k in mode_key.items():
            doc = data[k]
            d = doc["degree"]
            for z in range(-2, d - 1):
                A = main["assembly"](m, doc, z)
                B = second["main_form"](m, doc, 4 * z)[0]
                for U, V0 in zip(A, B, strict=True):
                    self.assertEqual([[v * 4 ** (d + 2) for v in row] for row in U], V0)
                a = main["null_vectors"](m, doc, z)
                b = second["kernels"](m, 4 * z)
                self.assertEqual([[[c * 4 for c in v] for v in Y] for Y in a], b)

    def test_common(self):
        a = deepcopy(data["binary"])
        a["sectors"][1]["joint"][0][-1] = "0"
        a["sectors"][0]["joint"][0][-1] = "1"
        with self.assertRaises(AssertionError):
            main["test_tables"](a)
        with self.assertRaises(AssertionError):
            second["check"]("P", a)

    def test_bad_supports(self):
        for key in ("right", "left"):
            d = deepcopy(data["mixed"])
            d[key]["joint"].append([0, 4, "1", "0", "0", "0"])
            with self.assertRaises(AssertionError):
                main["assembly"]("M", d, 0)
            with self.assertRaises(AssertionError):
                second["main_form"]("M", d, 0)
        d = deepcopy(data["binary"])
        d["sectors"][0]["pairs"].append([48, 51, "1", "0", "0", "0"])
        with self.assertRaises(AssertionError):
            main["assembly"]("P", d, 0)
        with self.assertRaises(AssertionError):
            second["main_form"]("P", d, 0)

    def test_bad_coefficient(self):
        d = deepcopy(data["mixed"])
        d["charges"][0][5] = str(1 + int(d["charges"][0][5]))
        with self.assertRaises(AssertionError):
            main["prepared"]("M", d, 1)
        with self.assertRaises(AssertionError):
            second["sample"]("M", d, 4)

    def test_negative(self):
        A = [[3, 4], [4, 4]]
        with self.assertRaises(ArithmeticError):
            main["positive"](A, 1, [1, 1], 125)
        with self.assertRaises(ValueError):
            second["det"](A)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable assertions")
    unittest.main(verbosity=2)
