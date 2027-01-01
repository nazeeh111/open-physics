"""Optional numerical proposal for the dodecagonal experiments.

Requires NumPy. Analytical pressure-constrained Newton steps on
quadratic triangular fans, reduced by symmetries of the site arrays.
"""

import gzip
import json
import sys
from collections import Counter
from functools import cache
from pathlib import Path

import numpy as np
from wheel import D, diagram, sites

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "challengers"))
import export


def normalize(v):
    return v / np.linalg.norm(v)


def orthogonal(mode, L):
    """Point operations of the marked triangular supercell and compatible strains."""
    G = []
    for a in range(0, 12, 2):
        c, s = D[a]
        R0 = np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])
        for f in [1, -1]:
            for h in [1, -1]:
                R = R0 @ np.diag([1, f, h])
                m = L @ R.T @ np.linalg.inv(L)
                if np.max(abs(m - np.rint(m))) > 1e-8:
                    continue
                G.append(R)
    E = [np.diag([1.0, 1.0, -2.0])]
    if mode == "shift":
        E.append(np.diag([1.0, -1.0, 0.0]))
    if mode == "stripe":
        v = D[2]
        w = D[5]
        M = np.zeros((3, 3))
        M[:2, :2] = np.outer(v, v) - np.outer(w, w)
        E.append(M)
    for R in G:
        for A in E:
            assert np.max(abs(A @ R - R @ A)) < 1e-10, (mode, R, A)
    return np.array(G), np.array(E)


def setup(mode):
    X, L, names = sites(mode)
    F, W = diagram(X, L)
    G, E = orthogonal(mode, L)
    return X, L, F, G, E, names


@cache
def rule(q):
    """Quadrature in the order centre, left, right, radial midpoints, rim midpoint."""
    x, w = np.polynomial.legendre.leggauss(q)
    x = (x + 1) * 0.5
    w = w * 0.5
    u, v = np.meshgrid(x, x, indexing="ij")
    weight = ((1 - u) * np.outer(w, w)).ravel()
    u = u.ravel()
    v = (1 - u) * v.ravel()
    c = 1 - u - v
    return [
        weight,
        np.array(
            [c * (2 * c - 1), u * (2 * u - 1), v * (2 * v - 1), 4 * c * u, 4 * c * v, 4 * u * v]
        ).T,
        np.array([1 - 4 * c, 4 * u - 1, u * 0, 4 * (c - u), -4 * v, 4 * v]).T,
        np.array([1 - 4 * c, u * 0, 4 * v - 1, -4 * u, 4 * (c - v), 4 * u]).T,
    ]


class Film:
    def __init__(self, mode):
        X, L, F, G, E, names = setup(mode)
        self.mode = mode
        self.X = X
        self.L = L
        self.n = len(X)
        self.E = E
        self.names = names
        inv = np.linalg.inv(L)
        self.raw = []
        self.reps = []
        self.faces = []

        def keys(V):
            return np.rint((V @ inv % 1) * 10**6).astype(int) % 10**6

        def key(v):
            return tuple(keys(v))

        def orbit(v):
            return keys(G @ v)

        sites = {key(x): i for i, x in enumerate(X)}
        self.classes = np.full(len(X), -1)
        mult = []
        for i, x in enumerate(X):
            if self.classes[i] != -1:
                continue
            J = set(sites[tuple(k)] for k in orbit(x))
            assert all(self.classes[k] == -1 for k in J)
            self.classes[list(J)] = len(mult)
            mult.append(len(J))
        self.mult = np.array(mult)
        self.m = len(mult)
        self.size = 0
        nodes = {}

        def mode_at(y, B=None, edge=False):
            # Visit an orbit once. Average over its stabilizer, restricting
            # edge motion to the transverse plane and face motion to its normal.

            k = key(y)
            if k not in nodes:
                coords = [tuple(h) for h in orbit(y)]
                if B is None:
                    P = np.eye(3)
                else:
                    b = normalize(B)
                    P = np.eye(3) - np.outer(b, b) if edge else b[:, None]
                stab = G[np.array([h == k for h in coords])]
                H, s, _ = np.linalg.svd(stab.mean(axis=0) @ P, full_matrices=False)
                H = H[:, s > 1e-6]
                ids = list(range(self.size, self.size + H.shape[1]))
                self.size += len(ids)
                for v, R in zip(coords, G):
                    nodes[v] = (ids, R @ H)
            return nodes[k]

        triangles = {}
        for face, (i, j, t, P) in enumerate(F):
            self.faces.append((i, j, *t, len(P)))
            c = P.mean(axis=0)
            y = X[j] + t @ L
            normal = y - X[i]
            k_center = mode_at(c, normal)
            verts = [mode_at(v) for v in P]
            radial = [mode_at((c + v) * 0.5, normal) for v in P]
            for l, u in enumerate(P):
                r = (l + 1) % len(P)
                v = P[r]
                edge = mode_at((u + v) * 0.5, v - u, True)
                cols = sorted(
                    {h for ids, _ in [k_center, *verts, radial[l], radial[r], edge] for h in ids}
                )
                Z = np.zeros((6, 3, len(cols)))

                def add(slot, value, weight=1.0):
                    ids, M = value
                    for k, idx in enumerate(ids):
                        Z[slot, :, cols.index(idx)] += weight * M[:, k]

                add(0, k_center)
                for val in verts:
                    add(0, val, 1 / len(P))
                add(1, verts[l])
                add(2, verts[r])
                Z[3] = (Z[1] + Z[0]) * 0.5
                Z[4] = (Z[2] + Z[0]) * 0.5
                Z[5] = (Z[1] + Z[2]) * 0.5
                add(3, radial[l])
                add(4, radial[r])
                add(5, edge)
                Q = np.stack([c, u, v, 0.5 * (c + u), 0.5 * (c + v), 0.5 * (u + v)])
                pos = len(self.raw)
                self.raw.append((np.array(cols, int), Q, Z, i, j, X[i], y))
                k = key((c + u + v) / 3)
                assert k not in triangles
                triangles[k] = pos
        seen = set()
        for idx, (I, Q, Z, i, j, x, y) in enumerate(self.raw):
            if idx in seen:
                continue
            group = set(triangles[tuple(h)] for h in orbit(Q[:3].mean(axis=0)))
            assert seen.isdisjoint(group)
            seen.update(group)
            self.reps.append((I, Q, Z, self.classes[i], self.classes[j], x, y, len(group)))
        print(
            "symmetries",
            len(G),
            "classes",
            self.m,
            "shape",
            self.size,
            "strain",
            len(E),
            "triangles",
            len(self.raw),
            "orbit reps",
            len(self.reps),
            flush=True,
        )

    def transform(self, x):
        val, v = np.linalg.eigh(np.einsum("i,ijk->jk", x[self.size :], self.E))
        return (v * np.exp(val)) @ v.T

    def calc(self, x, p, q=5, hessian=True):
        """Assemble area, volumes and the constrained Newton system.

        Strains commute and have zero trace. Their action on the area
        vector is inverse to their action on positions. The derivative
        of volume is assembled on closed chambers before pressure coupling.
        """
        d = self.size + len(self.E)
        T = self.transform(x)
        vol = np.zeros(self.m)
        area = 0
        low = 1e5
        grad = np.zeros(d + self.m - 1)
        H = np.zeros((len(grad), len(grad)))
        w, L, R, S = rule(q)

        def flat(B):
            return B.reshape(3 * len(w), -1)

        for I, Q, Z, i, j, s, r, m in self.reps:
            P = (Q + (Z @ x[I])) @ T
            Y = L @ P
            A = R @ P
            B = S @ P
            J = np.cross(A, B)
            t = np.linalg.norm(J, axis=1)
            N = J / t[:, None]
            W = m * w
            area += W @ t
            Ya = np.einsum("ij,ij->i", Y - s @ T, J)
            Yb = np.einsum("ij,ij->i", r @ T - Y, J)
            low = min(low, np.min(Ya), np.min(Yb))
            vol[i] += W @ Ya / 3
            vol[j] += W @ Yb / 3
            if not hessian:
                continue
            h = len(I)
            D = (Z.transpose(0, 2, 1) @ T).transpose(0, 2, 1).reshape(6, 3 * h)
            dY, dA, dB = ((K @ D).reshape(len(w), 3, h) for K in (L, R, S))
            dJ = np.cross(dA, B[:, :, None], axis=1) + np.cross(A[:, :, None], dB, axis=1)
            JX = np.concatenate((dJ, -np.einsum("nij,qj->qin", self.E, J)), axis=2)
            dt = np.einsum("qi,qik->qk", N, JX)
            dv = W @ np.einsum("qi,qik->qk", J, dY)
            g = W @ dt
            g[:h] -= (p[i] - p[j]) * dv
            v = W / t
            K = flat(JX).T @ flat(JX * v[:, None, None]) - dt.T @ (dt * v[:, None])
            M = flat(dB).T @ flat(np.cross((W[:, None] * N)[:, :, None], dA, axis=1))
            M -= 0.5 * (p[i] - p[j]) * flat(dY).T @ flat(dJ * W[:, None, None])
            K[:h, :h] += M + M.T
            energy = np.einsum("nij,qj->qin", self.E, W[:, None] * N)
            C = -flat(dJ).T @ flat(energy)
            K[:h, h:] += C
            K[h:, :h] += C.T
            K[h:, h:] -= flat(JX[:, :, h:]).T @ flat(energy)
            O = np.r_[I, np.arange(self.size, d)]
            grad[O] += g
            H[np.ix_(O, O)] += K
            for group, sign in [(i, -1), (j, 1)]:
                if not group:
                    continue
                H[I, d + group - 1] += sign * dv
                H[d + group - 1, I] += sign * dv
        grad[d:] = self.mult[1:] - vol[1:]
        return 2 * area / self.n, vol / self.mult, low, grad, H

    def solve(self):
        d = self.size + len(self.E)
        x = np.zeros(d)
        p = np.zeros(self.m)
        for step in range(8):
            A, V, m, g, H = self.calc(x, p)
            print(
                "step",
                step,
                "S",
                A,
                "V",
                np.max(abs(V - 1)),
                "min",
                m,
                "res",
                max(abs(g)),
                flush=True,
            )
            assert m > 1e-5
            if max(abs(g)) < 2e-10:
                break
            z = np.linalg.solve(H, -g)
            x += z[:d]
            p[1:] += z[d:]
            del H
        assert max(abs(g)) < 2e-10
        Ah, Vh, m, *_ = self.calc(x, p, 9, False)
        print("fine", Ah, "V", np.max(abs(Vh - 1)), "strain", x[self.size :], flush=True)
        assert abs(A - Ah) < 1e-11 and max(abs(Vh - 1)) < 1e-10
        return x, p

    def save(self, x, p, target):
        T = self.transform(x)
        Y = np.array([((Q + Z @ x[I]) @ T)[[0, 4, 2, 3, 5, 1]] for I, Q, Z, *_ in self.raw])
        with open(target, "xb") as f:
            np.savez_compressed(
                f,
                sites=self.X @ T,
                periods=self.L @ T,
                faces=np.array(self.faces, dtype=np.int64),
                nodes=Y,
                pressures=p[self.classes],
                names=np.array(self.names),
            )


def audit(name, path):
    """Reintegrate the complete cell array, skipping the orbit reduction."""
    f = np.load(path, allow_pickle=False)
    M = f["nodes"]
    Y = f["sites"]
    L = f["periods"]
    n = len(Y)
    W = f["faces"]
    types = np.bincount(W[:, :2].ravel())
    classes = Counter(types.tolist())
    T, Z, P = W[:, 0], W[:, 1], W[:, -1]
    print(
        name,
        "faces",
        len(W),
        "sites",
        n,
        "triangle samples",
        len(M),
        "classes",
        classes,
        flush=True,
    )
    print(
        name,
        "pair-category histogram",
        Counter((int(min(a, b)), int(max(a, b)), int(c)) for a, b, c in zip(types[T], types[Z], P)),
        flush=True,
    )
    print(name, "max abs pressure", float(max(abs(f["pressures"]))), flush=True)
    A = np.repeat(W, P, axis=0)
    faces = np.zeros(n)
    volume = np.zeros(n)
    for side in [0, 1]:
        ids = A[:, side]
        O = Y[ids] + side * (A[:, 2:5] @ L)
        X = M - O[:, None, :]
        z, w = np.polynomial.legendre.leggauss(10)
        t = (z + 1) * 0.5
        u, v = np.meshgrid(t, t, indexing="ij")
        wt = (np.outer(w, w) * 0.25 * (1 - u)).ravel()
        u = u.ravel()
        v = (1 - u) * v.ravel()
        c = 1 - u - v
        B = np.stack(
            [c * (2 * c - 1), 4 * c * v, v * (2 * v - 1), 4 * c * u, 4 * u * v, u * (2 * u - 1)],
            axis=1,
        )
        R = np.stack([1 - 4 * c, -4 * v, u * 0, 4 * (c - u), 4 * v, 4 * u - 1], axis=1)
        S = np.stack([1 - 4 * c, 4 * (c - v), 4 * v - 1, -4 * u, 4 * u, u * 0], axis=1)
        for k in range(0, len(X), 300):
            sl = slice(k, k + 300)
            V = X[sl]
            N = np.cross(R @ V, S @ V)
            h = np.sum((B @ V) * N, axis=2)
            assert np.min(h * (1 - 2 * side)) > 1e-5
            area = np.sqrt(np.sum(N * N, axis=2)) @ wt
            vol = h @ wt * ((1 - 2 * side) / 3)
            faces += np.bincount(ids[sl], area, minlength=n)
            volume += np.bincount(ids[sl], vol, minlength=n)
    print(name, "full", faces.mean(), "volume max", max(abs(volume - 1)), flush=True)
    assert max(abs(volume - 1)) < 1e-10
    print(name, "by type", {k: faces[types == k].sum() for k in classes}, flush=True)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    if len(sys.argv) < 3:
        raise SystemExit("usage: propose.py NEW_OUTPUT_DIRECTORY CASE [CASE ...]")
    output = Path(sys.argv[1])
    output.mkdir(exist_ok=False, parents=True)
    for mode in sys.argv[2:]:
        if mode not in ("square", "base", "turned", "sparse", "dense", "stripe", "align", "shift"):
            raise SystemExit("Unknown case")
        print(mode, flush=True)
        chart = Film(mode)
        x, p = chart.solve()
        temp = output / (mode + ".npz")
        chart.save(x, p, temp)
        audit(mode, temp)
        data = export.rounded(temp)
        plain = json.dumps(data, separators=(",", ":")).encode()
        dest = output / (mode + ".json.gz")
        with dest.open("xb") as stream:
            stream.write(gzip.compress(plain, mtime=0))
        assert gzip.decompress(dest.read_bytes()) == plain
        if (HERE / dest.name).exists():
            print(
                "matches archived decompressed bytes",
                plain == gzip.decompress((HERE / dest.name).read_bytes()),
            )


if __name__ == "__main__":
    main()
