"""Optional finite-dimensional search that generated the three prism templates.

The polyhedral vertices, shared side traces and internal fan centres move.
The final arithmetic verifier performs the exact volume correction.
"""

import json
import math
import sys
from collections import defaultdict
from itertools import combinations
from math import sqrt
from pathlib import Path

import numpy as np


def geometry(t):
    """Clip the initial weighted diagram to a slab of height one.

    Runs once on the square and once on each of the two triangle types.
    Negative face indices indicate the prism sides and caps.
    """
    a = sqrt(3)
    corners = (
        np.array([[0.0, 0.0], [2.0, 0.0], [1.0, a]])
        if t == 3
        else np.array([[0.0, 0.0], [2.0, 0.0], [2.0, 2.0], [0.0, 2.0]])
    )
    sides = []
    sites = []
    labels = []
    weights = []

    def add(x, z, name, w):
        sites.append([*x, z])
        labels.append(name)
        weights.append(w)

    for i, (x, y) in enumerate(zip(corners, np.roll(corners, -1, axis=0))):
        add(x, 0.5, "v" + str(i), 0)
        h = 0 if t == 3 or i % 2 == 0 else 1
        d = y - x
        N = np.array([d[1], -d[0]]) * 0.5
        m = 0.5 * (x + y)
        add(m, h, "e" + str(i), 0.01)
        if t == 4:
            add(m - N * 0.5, 1 - h, "k" + str(i), 0)
        sides.append(np.r_[N, 0, N @ x])
    if t == 3:
        add(np.array([1.0, a / 3]), 1, "k0", 1 / 12)
    sides += [np.array([0.0, 0.0, -1.0, 0.0]), np.array([0.0, 0.0, 1.0, 1.0])]
    X = np.array(sites)
    S = np.array(sides)
    keys = {}
    Y = []
    faces = []
    for i, x in enumerate(X):
        j = np.delete(np.arange(len(X)), i)
        D = X[j] - x
        R = np.vstack([D, S[:, :3]])
        b = np.r_[((D * D).sum(axis=1) + weights[i] - np.array(weights)[j]) / 2 + D @ x, S[:, 3]]
        T = np.array(list(combinations(range(len(R)), 3)))
        T = T[abs(np.linalg.det(R[T])) > 1e-6]
        P = np.linalg.solve(R[T], b[T][..., None])[..., 0]
        P = P[np.max(P @ R.T - b, axis=1) < 1e-7]
        P = np.unique(np.round(P, 11), axis=0)
        for l, N in enumerate(R):
            Z = P[abs(P @ N - b[l]) < 1e-7]
            if len(Z) < 3 or (l < len(j) and j[l] < i):
                continue
            J = j[l] if l < len(j) else -1 - (l - len(j))
            U = Z - Z.mean(axis=0)
            z = np.cross(N, U[0])
            z *= np.linalg.norm(U[0]) / np.linalg.norm(z)
            Z = Z[np.argsort(np.arctan2(U @ z, U @ U[0]))]
            ids = []
            for v in Z:
                k = tuple(np.rint(v * 10**8).astype(int))
                if k not in keys:
                    keys[k] = len(Y)
                    Y.append(v)
                ids.append(keys[k])
            faces.append((i, int(J), ids))
    return corners, X, labels, np.array(Y), faces


V = (48 + 28 * math.sqrt(3)) / 97
t = (math.sqrt(3) - 1.25 * V) / 3
u = (math.sqrt(3) - (1.25 + 1 / 6) * V) / 2
s = (V - 2 * u - t) / 2
w = (V - 3 * t) / 2


def unit(A):
    return A / np.linalg.norm(A)


class Modules:
    """A common side trace couples otherwise independent vertex motions."""

    def __init__(self):
        # Two cap breakpoints, one horizontal junction coordinate and height.
        self.width = 4
        self.models = []
        for idx, (k, m) in enumerate([(4, 6), (3, 6), (3, 8)]):
            C, X, N, Y, F = geometry(k)
            tar = []
            for d in N:
                if d[0] == "e":
                    tar.append(V / 4)
                if d[0] == "k":
                    tar.append(V / 2)
                if d[0] == "v":
                    i = int(d[1])
                    if idx == 0:
                        tar.append(s if i < 2 else w)
                    if idx == 1:
                        tar.append(u if i else V / 6)
                    if idx == 2:
                        tar.append(t)
            print(idx, tar, sum(tar))
            assert abs(sum(tar) - (4 if idx == 0 else math.sqrt(3))) < 1e-10
            L = defaultdict(set)
            for i, j, P in F:
                if j < 0:
                    for a in P:
                        L[a].add(-j - 1)
            Z = []
            for l, a in enumerate(Y):
                sides = [k1 for k1 in L[l] if k1 < k]
                cap = [k1 for k1 in L[l] if k1 >= k]
                E = []
                if not sides:
                    for r in range(2 if cap else 3):
                        E.append((self.width, np.eye(3)[r]))
                        self.width += 1
                elif len(sides) == 1:
                    side = sides[0]
                    h = int(idx == 0 and side % 2)
                    b = C[side]
                    d = (C[(side + 1) % k] - b) * 0.5
                    sign = 1 if d @ (a[:2] - b) < 1 else -1
                    param = int(abs(h - a[2]) > 0.9) if cap else 2
                    E.append((param, np.array([*d * sign, 0.0])))
                    if not cap:
                        E.append((3, np.array([0, 0, (1 - 2 * h)])))
                else:
                    assert len(sides) == 2 and cap
                Z.append(E)
            centers = []
            for i, j, P in F:
                if j >= 0:
                    centers.append(self.width)
                    self.width += 1
                else:
                    centers.append(None)
            self.models.append((m, C, X, N, Y, F, np.array(tar), Z, centers))
        self.nd = self.width + 1
        self.dim = self.nd + sum(len(z[3]) - 1 for z in self.models)
        self.faces = []
        self.vol0 = np.zeros(self.dim - self.nd)
        self.weight = []
        iv = 0
        for id, (m, C, X, N, Y, F, tar, Z, cc) in enumerate(self.models):
            L = len(N)
            self.vol0[iv : iv + L - 1] = tar[1:]
            self.weight.extend([m] * (L - 1))
            W = np.zeros((len(Y), 3, self.width))
            for i, E in enumerate(Z):
                for a, v in E:
                    W[i, :, a] = v
            for l, (i, j, P) in enumerate(F):
                Q = Y[P]
                B = W[P]
                G = B.mean(axis=0)
                if j >= 0:
                    G[:, cc[l]] = unit(X[j] - X[i])
                role = (
                    2 if j >= 0 else int((N[i][0] == "v") if -j - 1 >= len(C) else (N[i][0] == "k"))
                )
                for z in range(len(P)):
                    a = z
                    b = (z + 1) % len(P)
                    R = np.array([Q.mean(axis=0), Q[a], Q[b]])
                    H = np.stack([G, B[a], B[b]])
                    J = np.flatnonzero(np.any(H != 0, axis=(0, 1)))
                    self.faces.append(
                        (
                            m,
                            role,
                            iv + i - 1 if i else -1,
                            iv + j - 1 if j > 0 else -1,
                            R,
                            H[:, :, J],
                            J,
                        )
                    )
            iv += L - 1
        self.weight = np.array(self.weight)
        print("dof", self.nd, self.dim, "triangles", len(self.faces))

    def calc(self, z):
        """Constrained Newton system for triangular fans and an axial strain.

        Displacements tangent to fixed boundary planes contribute zero
        to the boundary flux in the volume derivatives. Internal fans
        count twice, and exposed physical cap and side regions once.
        """
        n = self.nd
        x = z[: self.width]
        g = np.zeros(self.dim)
        H = np.zeros((self.dim, self.dim))
        p = z[n:]
        E = np.array([1.0, 1.0, -2.0])
        T = np.exp(z[n - 1] * E)
        vol = np.zeros(len(p))
        area = 0.0
        minarea = 100
        for m, role, i, j, Q, Z, I in self.faces:
            Y = (Q + Z @ x[I]) * T
            A = Y[1] - Y[0]
            B = Y[2] - Y[0]
            J = np.cross(A, B)
            y = np.linalg.norm(J)
            minarea = min(minarea, y)
            v = J @ Y[0] / 6
            if i >= 0:
                vol[i] += v
            if j >= 0:
                vol[j] -= v
            area += m * role * y * 0.5
            if not role:
                continue
            a = J / y
            D = Z * T[None, :, None]
            dA = D[1] - D[0]
            dB = D[2] - D[0]
            dJ = np.cross(dA.T, B).T + np.cross(A, dB.T).T
            mat = np.column_stack([dJ, -E * J])
            dy = a @ mat
            dV = J @ D.sum(axis=0) / 6
            pressure = (p[i] if i >= 0 else 0) - (p[j] if j >= 0 else 0)
            r = role * dy * 0.5
            r[:-1] -= pressure * dV
            K = (mat.T @ mat - np.outer(dy, dy)) / y
            M = dB.T @ np.cross(a, dA.T).T
            K[:-1, :-1] += M + M.T
            mixed = -dJ.T @ (E * a)
            K[-1, :-1] += mixed
            K[:-1, -1] += mixed
            K[-1, -1] += J @ (a * E * E)
            K *= role * 0.5
            L = D.sum(axis=0).T @ dJ / 12
            K[:-1, :-1] -= pressure * (L + L.T)
            for k, sgn in [(i, -1), (j, 1)]:
                if k >= 0:
                    H[I, n + k] += sgn * m * dV
                    H[n + k, I] += sgn * m * dV
            ids = np.r_[I, n - 1]
            g[ids] += m * r
            H[np.ix_(ids, ids)] += m * K
        g[n:] = self.weight * (self.vol0 - vol)
        return 2 * area / (97 * V ** (2 / 3)), vol, g, H, minarea

    def solve(self):
        z = np.zeros(self.dim)
        for k in range(14):
            A, v, g, H, h = self.calc(z)
            print(
                "step",
                k,
                A,
                "max vol",
                max(abs(v - self.vol0)),
                "min area",
                h,
                "g",
                max(abs(g)),
                "side",
                z[:4],
                z[self.nd - 1],
                flush=True,
            )
            if max(abs(g)) < 1e-10:
                break
            dz = np.linalg.solve(H, -g)
            z += dz
        assert max(abs(g)) < 1e-9 and h > 1e-4
        return z


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: fit_slabs.py NEW_OUTPUT_JSON")
    q = 10**9
    M = Modules()
    z = M.solve()
    T = [round((a + b) * q / 2) * 2 for a, b in zip((0.37, 0.5, 0.685, 0.63), z[:4])]
    doc = dict(scale=q, height=round(math.exp(-3 * z[M.nd - 1]) * q), side=T, pieces=[])
    for h, (m, C, X, N, Y, F, tar, Z, cc) in enumerate(M.models):
        r = np.array([1.0, math.sqrt(3) if len(C) == 3 else 1.0, 1.0])
        corners = np.rint(C / r[:2] * q).astype(np.int64)
        P = Y.copy()
        for i, E in enumerate(Z):
            for a, v in E:
                P[i] += z[a] * v
        V = np.rint(P / r * q).astype(np.int64)
        for j, (x, y) in enumerate(zip(C, np.roll(C, -1, axis=0))):
            u = corners[j]
            v = corners[(j + 1) % len(C)]
            d = (y - x) * 0.5
            flip = int(len(C) == 4 and j % 2)
            for i, t in enumerate(P):
                if abs((t[:2] - x) @ np.array([d[1], -d[0]])) > 1e-6:
                    continue
                l = (t[:2] - x) @ d
                if l < 1e-6 or l > 2 - 1e-6:
                    continue
                if l > 1:
                    u0, v0 = v, u
                else:
                    u0, v0 = u, v
                cap = int(round(t[2])) if t[2] < 0.05 or t[2] > 0.95 else None
                p = T[2 if cap is None else cap ^ flip]
                V[i, :2] = u0 + (v0 - u0) // q * (p // 2)
                if cap is None:
                    V[i, 2] = q - T[3] if flip else T[3]
        assert np.max(abs(V / q - P / r)) < 1e-7
        ring = []
        for (i, j, R), b in zip(F, cc):
            if j >= 0:
                A = P[R].mean(axis=0)
                A += z[b] * (X[j] - X[i]) / np.linalg.norm(X[j] - X[i])
                center = np.rint(A / r * q).astype(np.int64).tolist()
            else:
                center = []
            ring.append([i, j, center, R])
        doc["pieces"].append([N, V.tolist(), ring])
    data = json.dumps(doc, separators=(",", ":")) + "\n"
    with Path(sys.argv[1]).open("x") as out:
        out.write(data)
    print("matches archive", data == Path(__file__).with_name("slabs.json").read_text())


if __name__ == "__main__":
    main()
