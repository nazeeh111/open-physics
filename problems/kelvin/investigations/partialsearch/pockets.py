"""Numerical search over vertex insertions. No proof uses the quadrature."""

import sys
from itertools import combinations
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "proofs"))
import curved as c

LEVELS = (1, 2, 3)
WIDTH = {1: 1 / 40, 2: 1 / 6, 3: 1 / 2}
REFERENCE = 5.2883389930871235
POWERS = np.r_[np.arange(1, 129) / 32, 5, 6, 8, 10, 12, 16, 20, 24, 32]
TYPES = ((4, 5, 5, 5, 6, 6), (5, 5, 5, 6, 6, 6), (4, 4, 6, 6, 6, 6))
NVERTICES = np.array([24, 16, 6])


def dot(a, b):
    return np.sum(a * b, axis=-1)


def quadrature(order):
    t, w = np.polynomial.legendre.leggauss(order)
    u, v = np.meshgrid((t + 1) / 2, (t + 1) / 2, indexing="ij")
    weights = ((1 - u) * np.outer(w, w) / 4).ravel()
    u, v = u.ravel(), ((1 - u) * v).ravel()
    bary = np.column_stack((1 - u - v, u, v))

    def basis(d):
        return np.stack([c.multi(k) * np.prod(bary**k, axis=1) for k in c.exps(d)], axis=1)

    value = basis(6)
    b5 = basis(5)
    du, dv = np.zeros_like(value), np.zeros_like(value)
    for k, t in enumerate(c.exps(5)):
        for i in range(3):
            r = c.exps(6).index(tuple(s + (i == j) for j, s in enumerate(t)))
            du[:, r] += 6 * ((i == 1) - (i == 0)) * b5[:, k]
            dv[:, r] += 6 * ((i == 2) - (i == 0)) * b5[:, k]
    assert abs(sum(weights) - 0.5) < 1e-13
    return weights, bary, value, du, dv


def patches():
    p, n, q, entries = c.build(HERE.parent / "refinement" / "graded66.json")
    assert p == n == 6
    for z, m, controls in entries:
        labels = (int(z[0] not in c.O[:2]), int(c.reverse(z)[0] not in c.O[:2]))
        for endpoint in (1, 2):

            def squared(a, b):
                x = c.sub(a, b)
                return c.dot(x, x)

            key = tuple(sorted(squared(a, b) for a, b in combinations(z[endpoint + 1], 2)))
            g = TYPES.index(key)
            for part in c.split(p, n):
                smallest = min(a[endpoint] for a in part)
                if smallest < 18:
                    continue
                # The exact volume correction is on a different little triangle.
                assert (34, 1, 1) not in part
                coords = [part[i][endpoint] // p for i in (0, -1, p)]
                vals = [1 - WIDTH.get(6 - k, 0) for k in coords]
                layer = 6 - smallest // p
                assert min(vals) == 1 - WIDTH[layer]
                X = np.array([controls[k] for k in part]) / q
                yield layer, g, m, labels, np.array(vals), X, np.array(z[1]) / 2


def table(data, level, order):
    w, bary, h, du, dv = quadrature(order)
    removed = np.zeros(3)
    count = np.zeros(3, dtype=int)
    pieces = {(i, j): [] for i in range(3) for j in range(2)}
    for k, g, m, labels, vals, X, N in data:
        if k > level:
            continue
        count[g] += m
        x, u, v = h @ X, du @ X, dv @ X
        J = np.cross(u, v)
        s = bary @ vals
        logbase = np.log((1 - WIDTH[level]) / s)
        removed[g] += m * (w @ np.linalg.norm(J, axis=1))
        for side, a in enumerate(labels):
            y = x - side * N
            K = ((vals[1] - vals[0]) * np.cross(y, v) + (vals[2] - vals[0]) * np.cross(u, y)) / s[
                :, None
            ]
            vol = (-1) ** side * m * w * dot(y, J) / 3
            assert vol.min() > 0 and logbase.max() <= 0
            pieces[g, a].append(np.stack((logbase, vol, m * w, dot(J, J), dot(J, K), dot(K, K))))
    assert np.array_equal(count, 12 * level**2 * NVERTICES)
    volumes, areas = np.zeros((2, 3, 2, len(POWERS)))
    for (g, a), rows in pieces.items():
        if not rows:
            continue
        logbase, vol, area, aa, ab, bb = np.hstack(rows)
        for p, b in enumerate(POWERS):
            r = np.exp(b * logbase)
            volumes[g, a, p] = vol @ (1 - r**3)
            areas[g, a, p] = area @ (r**2 * np.sqrt(aa - 2 * b * ab + b * b * bb))
    return removed, volumes, areas


def scores(data, level, order):
    removed, volumes, areas = table(data, level, order)
    scores = []
    for mask in range(1, 8):
        sel = [g for g in range(3) if (mask >> g) & 1]
        total = volumes[sel].sum(axis=0)
        left12 = 1 - total[0, :, None] / 2
        left14 = 1 - total[1, None, :] / 6
        fresh = (volumes[sel, 0, :, None] + volumes[sel, 1, None, :]) / NVERTICES[sel, None, None]
        cap = np.maximum(np.maximum(left12, left14), fresh.max(axis=0))
        added = areas[sel].sum(axis=0)
        change = added[0, :, None] + added[1, None, :] - removed[sel].sum()
        full = np.cbrt(cap) * (REFERENCE + change / 4)
        fraction = (total[0, :, None] + total[1, None, :]) / 8
        assert min(fraction.ravel()) > 0 and max(fraction.ravel()) < 1
        assert (
            np.max(abs(2 * left12 + 6 * left14 + np.einsum("g,gij->ij", NVERTICES[sel], fresh) - 8))
            < 1e-13
        )
        entry = change / np.einsum("g,gij->ij", NVERTICES[sel], fresh ** (2 / 3))
        ratio = (full - REFERENCE) / (2 * fraction)
        if sel == [2]:
            # No twelve-faced chamber touches this vertex class.
            assert np.max(abs(cap - 1)) < 1e-15
            take = slice(0, 1)
        else:
            take = slice(None)
        group = "".join("ABC"[g] for g in sel)
        features = np.stack((full, fraction, fresh.max(axis=0) / cap, entry, ratio, cap))
        scores.append((group, features[:, take, :]))
    return scores


def best(rows, metric, threshold=None):
    trials = []
    for group, a in rows:
        target = a[metric] if threshold is None else np.where(a[2] >= threshold, a[metric], np.inf)
        i, j = np.unravel_index(np.argmin(target), target.shape)
        if np.isfinite(target[i, j]):
            trials.append((target[i, j], group, i, j, a[:, i, j]))
    if not trials:
        return "none"
    _, group, i, j, values = min(trials, key=lambda r: r[0])
    b12 = "-" if group == "C" else str(round(32 * POWERS[i]))
    return f"{group} {b12} {round(32 * POWERS[j])} " + " ".join(f"{v:.10f}" for v in values)


def main():
    data = list(patches())
    print("Powers 1/32 through 128/32, then 5, 6, 8, 10, 12, 16, 20, 24, 32 by old cell type")
    print("Rows: selected classes, 32 b12, 32 b14, full area, fresh fraction,")
    print("largest normalized pocket, raw insertion cost, excess per fresh volume, raw cap")
    for level in LEVELS:
        a = scores(data, level, 16)
        b = scores(data, level, 32)
        diff = np.zeros(6)
        for (g, u), (l, v) in zip(a, b):
            assert g == l
            diff = np.maximum(diff, np.max(abs(u - v), axis=(1, 2)))
        print("Depth", level, "trials", sum(v.shape[1] * v.shape[2] for _, v in b))
        print("Max order 16 to 32 changes", " ".join(f"{x:.4g}" for x in diff))
        print("Largest pocket", f"{max(v[2].max() for _, v in b):.10f}")
        print("Least full area", best(b, 0))
        print("Least insertion cost", best(b, 3))
        print("Least excess per fresh volume", best(b, 4))
        print("Least full area with pocket >= .144", best(b, 0, 0.144))
        print("Minimum with all classes", best([b[-1]], 0), flush=True)


if __name__ == "__main__":
    main()
