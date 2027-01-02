"""Independent pointwise and quadrature checks on the reported cases.

The vector fields are evaluated directly in monomials at exact vertices.
The numerical tests use a different triangle map and differentiate the
radial cuts before forming their area and volume integrands.
"""

import json
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify as cert
import pockets as trial

c = cert.c


def fields():
    rows = json.loads((cert.HERE / "coefficients.json").read_text())["7"]
    weights = {(code, i, j, k): w for code, i, j, k, w in rows}
    scale = F(999926, 10**6) * cert.SCALE

    def field(i, V):
        def value(x, y, z, which):
            s = 0
            for (code, a, b, d), n in weights.items():
                if code != which:
                    continue
                s += n * x ** (2 * a) * y ** (2 * b) * z ** (2 * d)
                if code == "m" and b != d:
                    s += n * x ** (2 * a) * z ** (2 * b) * y ** (2 * d)
            return s

        if i < 2:
            step = 1 if i == 0 else -1
            return [
                V[r] * value(V[r], V[(r + step) % 3], V[(r - step) % 3], "p") / scale
                for r in range(3)
            ]
        a = c.O[i].index(next(x for x in c.O[i] if x % 2))
        x, y, z = V[a], V[(a + 1) % 3], V[(a + 2) % 3]
        axial = [x * value(x, y, z, "m"), y * value(x, y, z, "n"), z * value(x, z, y, "n")]
        return [axial[(r - a) % 3] / scale for r in range(3)]

    p, n, q, entries = c.build(cert.GRADE)
    count = 0
    for z, _, controls in entries:
        i, j = c.O.index(z[0]), c.O.index(c.reverse(z)[0])
        for part in c.split(p, n):
            # The correction control (34,1,1) is not an endpoint or one
            # of the first edge controls used for the tangent vectors.
            T = dict(zip(c.exps(p), part))
            for l in range(3):
                a = [0, 0, 0]
                a[l] = p
                keys = [T[tuple(a)]]
                for d in (1, 2):
                    b = a.copy()
                    b[l] -= 1
                    b[(l + d) % 3] += 1
                    keys.append(T[tuple(b)])
                assert (34, 1, 1) not in keys
                A, B, C = (controls[k] for k in keys)
                J = c.cross(c.sub(B, A), c.sub(C, A))
                X = tuple(F(x, q) for x in A)
                Y = tuple(x - F(a, 2) for x, a in zip(X, z[1]))
                u, v = field(i, X), field(j, Y)
                norm = max(c.dot(u, u), c.dot(v, v))
                h = c.dot(c.sub(u, v), J)
                assert norm < F(".6151") ** 2 and h > 0 and h * h >= c.dot(J, J) > 0
                count += 1
    print("Independent exact vertex checks", count, flush=True)


def rule(order):
    t, w = np.polynomial.legendre.leggauss(order)
    x, y = np.meshgrid((1 + t) / 2, (1 + t) / 2, indexing="ij")
    weight = (np.outer(w, w) * (1 - y) * 0.25).ravel()
    T = np.stack([y.ravel(), ((1 - x) * (1 - y)).ravel(), (x * (1 - y)).ravel()], axis=1)
    A = np.array(c.exps(6))
    H = np.prod(T[:, None, :] ** A, axis=2) * [c.multi(a) for a in c.exps(6)]
    D = A / T[:, None, :]
    return weight, T, H, H * (D[:, :, 1] - D[:, :, 0]), H * (D[:, :, 2] - D[:, :, 0])


def cases():
    cases = [
        (1, "C", 0, 10, 5.2889443892),
        (2, "C", 0, 9, 5.3139003820),
        (3, "C", 0, 7, 5.5178445853),
        (1, "A", 16, 15, 5.2912307367),
        (2, "A", 15, 14, 5.4083933902),
        (3, "A", 12, 11, 6.2490231648),
        (3, "AB", 112, 1024, 14.1436763527),
    ]
    weights, T, H, D, E = rule(40)

    def flux(x, j):
        return weights @ np.sum(x * j, axis=1) / 3

    def area(j):
        return weights @ np.linalg.norm(j, axis=1)

    data = list(trial.patches())
    for level, selected, b12, b14, expected in cases:
        lost = np.zeros(2)
        pocket = np.zeros(3)
        correction = 0
        for k, g, m, labels, vals, X, N in data:
            if k > level or "ABC"[g] not in selected:
                continue
            s = T @ vals
            u, v = D @ X, E @ X
            J = np.cross(u, v)
            correction -= m * area(J)
            for side, typ in enumerate(labels):
                b = (b12, b14)[typ] / 32
                y = H @ X - side * N
                r = ((1 - trial.WIDTH[level]) / s) ** b
                cut = r[:, None] * y
                U = r[:, None] * u - (b * (vals[1] - vals[0]) / s)[:, None] * cut
                V = r[:, None] * v - (b * (vals[2] - vals[0]) / s)[:, None] * cut
                j = np.cross(U, V)
                correction += m * area(j)
                volume = m * (-1) ** side * (flux(y, J) - flux(cut, j))
                assert volume > 0
                lost[typ] += volume
                pocket[g] += volume
        cap = max(max(1 - lost / [2, 6]), max(pocket / trial.NVERTICES))
        score = (trial.REFERENCE + correction / 4) * cap ** (1 / 3)
        print(level, selected, b12, b14, f"{score:.10f}", flush=True)
        assert abs(score - expected) < 1e-8


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    fields()
    cases()
