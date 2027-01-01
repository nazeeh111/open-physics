"""A graded reparametrization of the degree-six film. This script proposes data only."""

import json
import math
import sys
import time
from functools import lru_cache
from math import sqrt
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "proofs"))
import curved as c


def ber(p, L):
    return np.stack([c.multi(t) * np.prod(L**t, axis=-1) for t in c.exps(p)], axis=-1)


@lru_cache(None)
def lag(p):
    return np.linalg.inv(ber(p, np.array(c.exps(p)) / p))


@lru_cache(None)
def rule(p, q):
    t, w = np.polynomial.legendre.leggauss(q)
    t = (1 + t) * 0.5
    u, v = np.meshgrid(t, t, indexing="ij")
    L = np.stack([1 - u, u * (1 - v), u * v], axis=-1).reshape(-1, 3)
    B = ber(p, L)
    D = ber(p - 1, L)
    M = np.zeros((2,) + B.shape)
    which = {k: i for i, k in enumerate(c.exps(p))}
    for i, t0 in enumerate(c.exps(p - 1)):
        for j in range(3):
            t = list(t0)
            t[j] += 1
            if j:
                M[j - 1, :, which[tuple(t)]] += p * D[:, i]
            else:
                M[:, :, which[tuple(t)]] -= p * D[:, i]
    return (np.outer(w, w) * u * 0.25).ravel(), np.array([B, *M]) @ lag(p)


def grade(T, n, exponent):
    t = T / n
    for j in [1, 2]:
        r = 1 - t[j]
        if 0 < r < 0.5:
            scale = (2 * r) ** (exponent - 1)
            t *= scale
            t[j] = 1 - r * scale
    return t


def sample(controls, T, p, n):
    # Locate each requested point in the old triangular subdivision.
    X = np.zeros((len(controls), len(T), 3))
    assigned = np.zeros(len(T), bool)
    for f in c.split(p, n):
        ids = [0, -1, p]
        Y = np.linalg.solve(np.array(f)[ids].T, T.T * (p * n)).T
        take = (np.min(Y, axis=1) > -2e-12) & (~assigned)
        assigned |= take
        if np.any(take):
            coeff = np.array([[P[k] for k in f] for P in controls])
            X[:, take, :] = ber(p, Y[take]) @ coeff
    assert np.all(assigned)
    return X


class Layout:
    """Vary vertices, transverse edge coordinates and normal film coordinates.

    The dense Hessian is practical only on the eight symmetry representatives.
    The exact reference skeleton identifies each orbit and its stabilizer.
    """

    def __init__(self, p, n, exponent):
        self.p = p
        self.n = n
        P, N, Q, E = c.build(ROOT / "results/fans64.json")
        self.E = E
        self.L = L = c.exps(p * n)
        which = {k: i for i, k in enumerate(L)}
        parts = c.split(p, n)
        self.indices = np.array([[which[k] for k in f] for f in parts])
        pts = np.zeros((len(L), 3))
        for k, sub in zip(self.indices, parts):
            corners = np.array(sub)[[0, -1, p]] / p
            pts[k] = np.array(c.exps(p)) / p @ np.array([grade(t, n, exponent) for t in corners])
        self.x0 = sample([t[2] for t in E], pts, P, N) / Q
        self.frames = self.coordinates()
        self.el = []
        for a, (tag, w, _) in enumerate(E):
            for i, f in enumerate(self.indices):
                cols = sorted({j for k in f for j in self.frames[a, k][0]})
                Z = np.zeros((3 * len(f), len(cols)))
                for k, node in enumerate(f):
                    J, B = self.frames[a, node]
                    Z[k * 3 : k * 3 + 3, [cols.index(j) for j in J]] = B
                self.el.append(
                    (a, i, w, tag[0] in c.O[:2], self.x0[a, f], np.array(cols, dtype=int), Z)
                )
        print("p n grade dofs elements", p, n, exponent, self.size, len(self.el), flush=True)

    def coordinates(self):
        # Match knot orbits using integer barycentrics on the rational reference.
        sk = c.skeleton()
        scale = math.lcm(2, *(u.denominator for t in sk.values() for y in t for u in y))
        group = np.array(
            [
                np.eye(3, dtype=int)[list(perm)] * np.array(sign)[:, None]
                for perm, sign, _ in c.GROUP
            ]
        )
        frames = {}
        idx = {}
        size = 0
        den = scale * self.p * self.n
        self.symdata = {}
        for a, (tag, w, _) in enumerate(self.E):
            X = np.array([[int(u * scale) for u in y] for y in sk[tag]])
            t = np.array([c.O[g[2][c.O.index(tag[0])]] for g in c.GROUP]) * den // 2
            Y = (np.array(self.L) @ X) @ group.transpose(0, 2, 1) + t[:, None, :]
            V = Y % (2 * den)
            for i, k in enumerate(self.L):
                y = V[:, i]
                order = np.lexsort(y.T[::-1])
                j = order[0]
                key = tuple(y[j])
                J = np.flatnonzero(np.all(y == y[j], axis=1))
                A = group[j].T
                self.symdata[a, i] = (
                    key,
                    A,
                    t[j] // (den // 2) - 4 * (Y[j, i] // (2 * den)),
                    group[J] @ A,
                )
                if key not in idx:
                    if k[0]:
                        B = np.array(tag[1], float)[:, None]
                    elif k[1] * k[2] == 0:
                        B = np.eye(3)
                    else:
                        d = X[1] - X[2]
                        B = np.eye(3) - np.outer(d, d) / (d @ d)
                    U, s, _ = np.linalg.svd(np.mean(group[J], axis=0) @ B, full_matrices=False)
                    basis = U[:, s > 1e-6]
                    idx[key] = (list(range(size, size + basis.shape[1])), basis)
                    size += basis.shape[1]
                I, F = idx[key]
                frames[a, i] = (I, A @ F)
        self.size = size
        return frames

    def compute(self, x, pressure, q, newton=True):
        """Sum area, volume and the constrained Newton system.

        The closed twelve-sided surfaces give dV = integral dX dot J.
        All derivatives of volume are taken after assembling the faces.
        """
        wt, (L, R, S) = rule(self.p, q)
        area = 0
        vol = 0
        g = np.zeros(self.size)
        b = np.zeros(self.size)
        if newton:
            H = np.zeros((self.size + 1, self.size + 1))
        for a, i, w, d, X, I, Z in self.el:
            Y = X + (Z @ x[I]).reshape(X.shape)
            u = R @ Y
            v = S @ Y
            j = np.cross(u, v)
            y = np.sqrt((j * j).sum(axis=1))
            unit = j / y[:, None]
            area += w * (wt @ y)
            if d:
                vol += w / 3 * (wt @ ((L @ Y * j).sum(axis=1)))
            if not newton:
                continue
            du = R @ Z.reshape(len(X), -1)
            dv = S @ Z.reshape(len(X), -1)
            dx = L @ Z.reshape(len(X), -1)
            du, dv, dx = (a.reshape(len(wt), 3, -1) for a in (du, dv, dx))
            # Jacobian differential du x v + u x dv
            dj = np.cross(du, v[:, :, None], axis=1) + np.cross(u[:, :, None], dv, axis=1)
            dy = np.einsum("qi,qik->qk", unit, dj)
            g[I] += w * (wt @ dy)
            if d:
                b[I] += w * (wt @ np.einsum("qi,qik->qk", j, dx))
            W = wt / y

            def flat(A):
                return A.reshape(len(wt) * 3, -1)

            K = flat(dj).T @ flat(dj * W[:, None, None]) - dy.T @ (dy * W[:, None])
            D = flat(dv).T @ flat(np.cross((wt[:, None] * unit)[:, :, None], du, axis=1))
            if d:
                D -= 0.5 * pressure * flat(dx).T @ flat(wt[:, None, None] * dj)
            H[np.ix_(I, I)] += w * (K + D + D.T)
        if not newton:
            return area / 4, vol
        H[-1, :-1] = b
        H[:-1, -1] = b
        return area / 4, vol, np.r_[g - pressure * b, vol - 2], H

    def solve(self, iters=5):
        start = time.monotonic()
        x = np.zeros(self.size)
        p = 0.1662020063
        q = math.ceil(1.5 * self.p) + 1
        for i in range(iters + 1):
            A, V, r, H = self.compute(x, p, q)
            print(
                i,
                f"A {A:.16g} V-2 {V - 2:.4g} pressure {p:.13g} residual {max(abs(r)):.4g} time {time.monotonic() - start:.2g}",
                flush=True,
            )
            if max(abs(r)) < 3e-12 or i == iters:
                break
            d = np.linalg.solve(H, -r)
            x += d[:-1]
            p -= d[-1]
            del H
        Ah, Vh = self.compute(x, p, q + 7, False)
        print(f"fine A {Ah:.17g} V {Vh:.17g} p {p:.13g}", flush=True)
        return x, p

    def save(self, x, path, scale=10**13):
        # Orbit-average Bézier coefficients before rounding once per orbit.
        value = {}
        all_values = {}
        for a, (tag, w, _) in enumerate(self.E):
            X = self.x0[a].copy()
            for i in range(len(X)):
                I, B = self.frames[a, i]
                X[i] += B @ x[I]
            C = lag(self.p) @ X[self.indices]
            for f, T in zip(self.indices, C):
                for i, v in zip(f, T):
                    key, A, b, U = self.symdata[a, i]
                    z = A.T @ v + b / 2
                    all_values.setdefault(key, []).append(z)
        maxdev = 0
        data = []
        for a, (tag, w, _) in enumerate(self.E):
            coef = []
            for i in range(len(self.L)):
                key, A, b, U = self.symdata[a, i]
                if key not in value:
                    z = np.array(all_values[key])
                    zz = z.mean(axis=0)
                    maxdev = max(maxdev, np.max(abs(z - zz)))
                    # Signed permutations and half-period translations
                    # preserve the nearest quarter grid.
                    center = np.rint(zz * 4).astype(np.int64) * (scale // 4)
                    h = np.rint(zz * scale).astype(np.int64) - center
                    y = (U @ h).mean(axis=0)
                    value[key] = center + np.rint(y).astype(np.int64)
                coef.append((A @ (value[key] - b * (scale // 2))).tolist())
            data.append([tag, coef])
        print("maximum orbit disagreement", maxdev, flush=True)
        assert maxdev < 2e-9
        Path(path).write_text(
            json.dumps(
                {"degree": self.p, "subdivisions": self.n, "scale": scale, "fans": data},
                separators=(",", ":"),
            )
            + "\n"
        )


def reps(data):
    p, n, q, E = c.build(data)
    specs = [(0, (0, 0, 1)), (5, (1, 1, 0)), (3, (0, 1, 0))]
    for f, a in specs:
        x, N = E[f][0][:2]
        b = c.cross(N, a)
        face = {}
        seen = set()
        for z, w, P in E:
            for g in c.GROUP:
                ZZ = c.move(g, z)
                for rev, T in enumerate([ZZ, c.reverse(ZZ)]):
                    if T[:2] != (x, N):
                        continue
                    if T in seen:
                        continue
                    seen.add(T)
                    flip = (c.sign(*g[:2]) < 0) != bool(rev)
                    B = {
                        ((k[0], k[2], k[1]) if flip else k): tuple(
                            r + rev * s * q // 2 for r, s in zip(c.ortho(g, v), N)
                        )
                        for k, v in P.items()
                    }
                    face[T] = B
        print("face", f, x, N, "polygons", len(face), a, b, flush=True)
        yield f, N, a, b, list(face.values()), q, p, n


def fit(f, N, a, b, face, q, p, n):
    points = np.array([[P[k] for k in g] for P in face for g in c.split(p, n)]) / q
    w, L = rule(p, 8)
    B = L @ np.linalg.inv(lag(p))
    X, U, V = [M @ points for M in B]
    J = np.cross(U, V)
    r = np.linalg.norm(J, axis=2)
    normal = J / r[:, :, None]
    d1 = np.sum(np.array(a) ** 2)
    d2 = np.sum(np.array(b) ** 2)
    xy = (X @ a).ravel(), (X @ b).ravel()
    u, v = (normal @ a).ravel(), (normal @ b).ravel()
    weights = np.sqrt((r * w).ravel())
    pressure = 0.1662020063 if f == 0 else 0
    x, y = xy
    d = 8
    k = [(i, j) for i in range(d + 2) for j in range(d + 2 - i) if i + j]

    def matrix(xx, yy):
        return (
            np.array([j * xx**i * yy ** max(0, j - 1) for i, j in k]).T,
            np.array([-i * xx ** max(i - 1, 0) * yy**j for i, j in k]).T,
        )

    A, C = matrix(x, y)
    H = np.vstack([A * weights[:, None] / sqrt(d1), C * weights[:, None] / sqrt(d2)])
    Z = np.r_[
        weights * (u - pressure * x / 2) / sqrt(d1), weights * (v - pressure * y / 2) / sqrt(d2)
    ]
    coeff = np.linalg.solve(H.T @ H, H.T @ Z)
    loss = 0.5 * np.sum((H @ coeff - Z) ** 2) * (6 if f == 3 else 24) / 4
    print("quadratic fit error", loss)
    rounded = [(i, j, round(float(r) * 10**10)) for (i, j), r in zip(k, coeff)]
    return [row for row in rounded if abs(row[2]) > 5]


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: propose.py NEW_OUTPUT_DIRECTORY")
    target = Path(sys.argv[1])
    target.mkdir(parents=True, exist_ok=False)
    data = target / "graded66.json"
    layout = Layout(6, 6, 2.7)
    x, _ = layout.solve()
    layout.save(x, data)
    streams = {str(args[0]): fit(*args) if args[0] != 3 else [] for args in reps(data)}
    (target / "streams.json").write_text(json.dumps(streams, separators=(",", ":")) + "\n")
    for p in [data, target / "streams.json"]:
        print(p.name, "matches archived bytes:", p.read_bytes() == (HERE / p.name).read_bytes())


if __name__ == "__main__":
    main()
