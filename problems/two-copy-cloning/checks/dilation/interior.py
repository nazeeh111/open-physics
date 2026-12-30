"""Log-determinant search for rational certificates. Only the proposal step needs NumPy."""

from fractions import Fraction as Q
from math import lcm

from proof import dual, failure, verify


def pack(point, squares):
    d = lcm(*(x.denominator for x in point))
    return {"scale": d, "point": [int(d * x) for x in point], "squares": squares}


def proposals(model, np):
    """Give the most recent strictly feasible Newton iterate and dual multipliers."""
    n = len(model.center) - 1
    blocks = []
    for dim, rows in model.blocks:
        indices = sorted({k - 1 for row in rows for k in row if k})
        slots = {i + 1: j for j, i in enumerate(indices)}
        slots[0] = len(indices)
        a = np.zeros((len(indices) + 1, dim, dim))
        for j in range(dim):
            for i in range(j + 1):
                for k, val in rows[j * (j + 1) // 2 + i].items():
                    a[slots[k], i, j] = a[slots[k], j, i] = float(val)
        blocks.append((np.array(indices, dtype=int), a[:-1], a[-1]))

    def system(x):
        for ix, a, b in blocks:
            f = b + np.einsum("i,ijk->jk", x[ix], a)
            c = np.linalg.cholesky(f)
            t = np.linalg.inv(c)
            yield ix, t @ a @ t.T, t

    x = np.array(model.center[1:], dtype=float)
    x[0] = 0.125
    for _ in range(55):
        try:
            # A rounded semidefinite boundary can still pass Cholesky.
            # Start halfway back to the known white point to give every
            # nonconstant block a strict margin before forming the Hessian.
            for _block in system(x):
                pass
            x[0] *= 0.5
            parts = list(system(x))
            break
        except np.linalg.LinAlgError:
            x[0] *= 0.5
    else:
        return
    # Maximize t*x[0] + sum_j log det L_j(x), increasing t after centering.
    t = 1.0
    for _ in range(210):
        rhs = np.zeros(n)
        rhs[0] = t
        normal = np.zeros((n, n))
        for ix, m, _ in parts:
            rhs[ix] += np.trace(m, axis1=1, axis2=2)
            a = m.reshape(len(ix), m.shape[1] * m.shape[2])
            normal[np.ix_(ix, ix)] += a @ a.T
        try:
            direction = np.linalg.solve(normal, rhs)
        except np.linalg.LinAlgError:
            return
        if not np.isfinite(direction).all():
            return
        changes = [np.einsum("i,ijk->jk", direction[ix], m) for ix, m, _ in parts]
        slopes = np.concatenate([np.linalg.eigvalsh(g) for g in changes])
        if np.linalg.norm(slopes) < 0.45:
            # Newton's equation balances all free coordinates. A sum of
            # squares is checked after integer rounding in either case.
            roots = [
                w.T @ np.linalg.cholesky(np.eye(len(g)) - g) / np.sqrt(t)
                for (_, _, w), g in zip(parts, changes)
            ]
            yield x.copy(), roots
            if t >= 2**31:
                return
            t *= 6
            continue
        least = slopes.min()
        step = min(1.0, -0.98 / least) if least < 0 else 1.0
        for _ in range(48):
            gain = t * step * direction[0] + np.log1p(step * slopes).sum()
            if gain > 0.05 * step * (direction @ rhs):
                trial = x + step * direction
                try:
                    parts = list(system(trial))
                    x = trial
                    break
                except np.linalg.LinAlgError:
                    pass
            step *= 0.5
        else:
            return


def search(model, precision=40):
    try:
        import numpy as np
    except ImportError as exc:
        raise ValueError(
            "search needs NumPy. Direct tests and verification are independent."
        ) from exc
    scale = 2**precision
    point = model.center
    upper, roots = Q(1), None
    seen = False
    for x, proposal in proposals(model, np):
        seen = True
        candidate = [
            [[round(float(v) * scale) for v in row] for row in root] for root in proposal
        ]
        try:
            bound = dual(model, candidate)
        except ValueError:
            bound = Q(1)
        if bound < upper:
            upper, roots = bound, candidate
        if x[0] > point[1]:
            point = [Q(1)] + [Q(round(float(z) * scale), scale) for z in x]
            point[1] = min(Q(1), max(Q(), point[1]))
    if not seen:
        raise ValueError("no numerical interior point found")
    # Try the endpoint exactly, then contract toward the verified white point.
    if point[1] > Q(999999, 1000000):
        trial = point.copy()
        trial[1] = Q(1)
        if failure(model, trial) is None:
            point = trial
    for loss in [Q()] + [Q(1, 2**e) for e in reversed(range(precision + 1))]:
        inside = [q * (1 - loss) + w * loss for q, w in zip(point, model.center, strict=True)]
        if failure(model, inside) is None:
            break
    else:
        raise ValueError("white channel did not pass")
    proof = pack(inside, roots)
    verify(model, proof)
    return proof
