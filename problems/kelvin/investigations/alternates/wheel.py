"""Dodecagon switches and a local power-diagram start for the film solve.

This floating search does not assert incidence or volume correctness.
The exact replay starts from the resulting compressed integer charts.
"""

import math
from collections import Counter, defaultdict
from itertools import combinations, product

import numpy as np

H = math.sqrt(3) / 2
A = 2 + 2 * H
U = A * np.array([[1, 0], [0.5, H]])
theta = np.arange(12) * math.pi / 6
D = np.stack((np.cos(theta), np.sin(theta)), axis=1)


def wheels(mode):
    """Return a periodic list of squares and triangles in one lift.

    I is a central triangle, B a square, O an outer triangle, G a gap.
    Fundamental translations use the triangular lattice basis U.
    """
    L, centers, bits = {
        "align": (np.array([[2, 0], [0, 2]]), [[0, 0], [1, 0], [0, 1], [1, 1]], "1000"),
        "shift": (np.array([[2, 0], [-1, 2]]), [[0, 0], [1, 0], [0, 1], [1, 1]], "1000"),
        "base": (np.eye(2), [[0, 0]], "0"),
        "turned": (np.eye(2), [[0, 0]], "1"),
        "stripe": (np.diag([2, 1]), [[0, 0], [1, 0]], "01"),
        "sparse": (np.array([[1, 1], [-1, 2]]), [[0, 0], [1, 0], [2, 0]], "100"),
        "dense": (np.array([[1, 1], [-1, 2]]), [[0, 0], [1, 0], [2, 0]], "011"),
    }[mode]
    L = L @ U
    tiles = []

    def add(name, *p):
        v = np.stack(p)
        assert np.max(abs(np.linalg.norm(v - np.roll(v, 1, axis=0), axis=1) - 1)) < 1e-10
        tiles.append((name, v))

    for x, b in zip(np.array(centers) @ U, bits):
        for k in range(6):
            i = 2 * k + int(b)
            y = x + D[i]
            z = x + D[(i + 2) % 12]
            u = D[(i + 1) % 12]
            add("I", x, y, z)
            add("B", y, z, z + u, y + u)
            add("O", y, y + D[i - 1], y + u)
        for h in (1, -1):
            p = x + (A / 2) * D[0] + 0.5 * h * D[3]
            add("G", p, p + D[h * 2], p + D[h * 4])
    return L, tiles


def square():
    return np.eye(2), [("B", np.array([[0, 0], [1, 0], [1, 1], [0, 1]]))]


def sites(mode):
    L, tiles = square() if mode == "square" else wheels(mode)
    inv = np.linalg.inv(L)

    def key(v):
        return tuple(np.rint(((v @ inv + 1e-8) % 1 - 1e-8) * 1e8).astype(int))

    def add(v, h, t):
        x = (v @ inv + 1e-8) % 1 - 1e-8
        X.append([*(x @ L), h])
        names.append(t)

    X = []
    names = []
    vertices = {}
    edges = defaultdict(list)
    for name, V in tiles:
        c = V.mean(axis=0)
        H = []
        for x, y in zip(V, np.roll(V, -1, axis=0)):
            vertices.setdefault(key(x), x)
            z = (x + y) * 0.5
            h = 0.5 * int(np.argmax(D @ (y - x)) % 2 == 0)
            H.append(h)
            edges[key(z)].append((name, z, h))
            if len(V) == 4:
                add((z + c) / 2, 0.5 - h, "square")
        if len(V) == 3:
            assert len(set(H)) == 1
            add(c, 0.5 - H[0], name)
    for v in vertices.values():
        for h in (0.25, 0.75):
            add(v, h, "column")
    for E in edges.values():
        assert len(E) == 2, E
        (r, x, h), (s, y, g) = E
        assert h == g
        add(x, h, "".join(sorted([r, s])))
    L3 = np.eye(3)
    L3[:2, :2] = L
    scale = (len(X) / np.linalg.det(L3)) ** (1 / 3)
    return np.array(X) * scale, L3 * scale, names


def shell(X, L):
    inv = np.linalg.inv(L)
    T = np.array(list(product(range(-2, 3), repeat=3)))
    for i, x in enumerate(X):
        shift = np.rint((x - X) @ inv).astype(int)
        Z = X + shift @ L - x
        Y = Z[None, :, :] + (T @ L)[:, None, :]
        R2 = np.einsum("ijk,ijk->ij", Y, Y)
        u, v = np.where((R2 > 1e-12) & (R2 < 2.16**2))
        order = np.argsort(R2[u, v])
        u = u[order]
        v = v[order]
        yield i, v, shift[v] + T[u], Y[u, v]


def prepare(X, L):
    # Candidate vertices come from triples of the nearest 22 planes.
    # Recheck all retained points against the longer shell when weights change.
    K = 22
    combinationsK = np.array(list(combinations(range(K), 3)))
    res = []
    for i, j, t, r in shell(X, L):
        J = np.array(r[:K])
        T = J[combinationsK]
        det = np.linalg.det(T)
        ok = abs(det) > 0.05
        T = T[ok]
        abc = combinationsK[ok]
        B = np.linalg.inv(T)
        radii = (J * J).sum(axis=1) * 0.5
        V = (B @ radii[abc][..., None])[..., 0]
        ok = (V @ J.T - radii).max(axis=1) < 0.08
        res.append((i, j, t, r, abc[ok], B[ok]))
    return res


def diagram(X, L):
    n = len(X)
    Q = prepare(X, L)
    W = np.zeros(n)
    for it in range(8):
        A = np.zeros(n)
        V = np.zeros(n)
        M = np.zeros((n, n))
        faces = []
        observed = Counter()
        for i, j, t, r, abc, B in Q:
            b = ((r * r).sum(axis=1) + W[i] - W[j]) / 2
            Y = (B @ b[abc][..., None])[..., 0]
            slack = Y @ r.T - b
            ok = np.max(slack, axis=1) < 1e-8
            Y = Y[ok]
            assert len(Y) > 0
            hit = abc[ok]
            assert np.max(np.linalg.norm(Y, axis=1)) < 0.9
            if (np.sum(abs(slack[ok]) < 1e-8, axis=1) > 3).any():
                raise ValueError("nonsimple", i)
            C = defaultdict(list)
            for h, T in enumerate(hit):
                for k in T:
                    C[k].append(h)
            observed[len(C)] += 1
            for m, Z in C.items():
                P = Y[Z]
                U = P - P.mean(axis=0)
                a = U[0]
                R = np.linalg.norm(r[m])
                T = r[m] / R
                h = np.cross(T, a)
                P = P[np.argsort(np.arctan2(U @ h, U @ a))]
                area = np.cross(P, np.roll(P, -1, axis=0)).sum(axis=0) @ T * 0.5
                A[i] += area
                V[i] += area * b[m] / (3 * R)
                M[i, i] += area / (2 * R)
                M[i, j[m]] -= area / (2 * R)
                if (i, j[m], *t[m]) < (j[m], i, *-t[m]):
                    faces.append((i, int(j[m]), t[m], P + X[i]))
        print(
            "step",
            it,
            "area",
            A.mean(),
            "dV",
            max(abs(V - 1)),
            "nv",
            V.sum() - n,
            "w",
            np.ptp(W),
            "types",
            observed,
            flush=True,
        )
        assert abs(V.sum() - n) < 1e-8
        if max(abs(V - 1)) < 1e-11:
            break
        W[1:] += np.linalg.solve(M[1:, 1:], 1 - V[1:])
    print(
        Counter(len(r[-1]) for r in faces),
        "gap",
        min(np.linalg.norm(P - np.roll(P, -1, axis=0), axis=1).min() for i, j, t, P in faces),
        flush=True,
    )
    assert max(abs(V - 1)) < 1e-11
    return faces, W
