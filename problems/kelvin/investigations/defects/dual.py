"""Numerical search for certificates. All estimates are checked separately."""

import argparse
import json
from itertools import combinations
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import factorized

from certify import name
from cubes import SCALE, area, cases, cones, geometry, length


def optimize(m, subdivide=0, steps=3001, rho=0.5):
    X, _, P, _ = geometry(m)
    own, ext, inside = cones(X, P, subdivide)
    n = len(X)
    r = len(own)
    seam = (
        sum(
            length(area(f))
            for row in P
            for j, f in row.items()
            if not isinstance(j, int)
        )
        / SCALE
    )
    b = np.zeros((r, n, 3))
    for k, a in ext:
        b[k, own[k]] += np.array(a, float) * 2
    b = b.ravel()
    # C collects every difference between labels including the outside label.
    unitrows = np.eye(n + 1)[:, :-1]
    pairs = np.array(
        [unitrows[a] - unitrows[d] for a, d in combinations(range(n + 1), 2)]
    )
    C = sp.kron(sp.eye(r), sp.kron(pairs, sp.eye(3)), format="csr")
    rows = []
    cols = []
    vals = []
    penalty = []
    for a, d, z in inside:
        w = np.array(z, float)
        size = np.linalg.norm(w)
        w = w / size
        for j in range(n):
            row = len(penalty)
            penalty.append(size)
            for i, sign in ((a, 1), (d, -1)):
                for h in range(3):
                    rows.append(row)
                    cols.append(3 * (i * n + j) + h)
                    vals.append(sign * w[h])
    # J measures normal jumps across artificial internal facets.
    J = sp.coo_matrix((vals, (rows, cols)), shape=(len(penalty), len(b))).tocsr()
    D = sp.vstack([C, J], format="csr")
    T = D.T.tocsr()
    solve = factorized((T @ D).tocsc())
    u = np.zeros(D.shape[0])
    z = np.zeros_like(u)
    print("dimensions", D.shape, "seam", round(float(seam), 7), flush=True)
    best = -1
    # ADMM for the linear objective b.x constrained by unit balls and
    # nonnegative jumps. The exact verifier also allows negative jumps
    # by paying for them explicitly.
    for it in range(steps):
        x = solve(T @ (z - u) + b / rho)
        y = D @ x
        p = y + u
        q = p[: C.shape[0]].reshape(-1, 3)
        q /= np.maximum(1, np.linalg.norm(q, axis=1))[:, None]
        p[C.shape[0] :] = np.maximum(p[C.shape[0] :], 0)
        u += y - p
        z = p
        if it in [0, 10, 100, 300] or it % 1000 == 0:
            norm = max(1, np.linalg.norm((C @ x).reshape(-1, 3), axis=1).max())
            loss = (
                -2
                * np.minimum(J @ x, 0).reshape(-1, n).min(axis=1)
                @ np.array(penalty)[::n]
            )
            raw = b @ x + seam
            lower = (b @ x - loss) / norm + seam
            print(
                it,
                "raw",
                round(float(raw), 7),
                "loss",
                round(float(loss), 7),
                "norm",
                round(float(norm), 7),
                "lower",
                round(float(lower), 7),
                flush=True,
            )
            if lower > best:
                best = lower
                candidate = x.reshape(r, n, 3) / norm
    return best, candidate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="write candidates to a new JSON file")
    output = parser.parse_args().output
    if output.exists():
        parser.error("provide a new output path")
    certificates = {}
    for m in cases():
        level = int(name(m) in ("000 002 021 201 220 222", "000 012 120 201 222"))
        print("matching", name(m), "subdivide", level, flush=True)
        _, z = optimize(m, level, 4201 if level else 1401)
        certificates[name(m)] = [level, np.rint(z * 10**7).astype(np.int64).tolist()]
    with output.open("x") as file:
        json.dump(certificates, file, separators=(",", ":"))
        file.write("\n")


if __name__ == "__main__":
    main()
