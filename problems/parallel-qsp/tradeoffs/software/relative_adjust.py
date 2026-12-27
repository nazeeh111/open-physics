"""Move only the extra roots, then require a continuous rational certificate."""

from fractions import Fraction as Q
from math import lcm
from poly import norm, add, scale, product, mul, require, number, evaluate
from roots import isolate, unpack
from direct import block
from cover_check import endpoint
from relative_check import interval


def adjust(base, more, rows, tol, steps=80):
    """Damped least squares on violations of the log inequalities.

    Each new object is normalized at 1. All constraints vanish or have
    slack there, so we weight the near-endpoint rows more heavily.
    """
    import numpy as np

    if not base or not more:
        return
    count = 30 * max(max(map(len, rows)), len(more), 10)
    x = np.cos(np.arange(1, count + 1) * np.pi / count)

    def logs(roots):
        a, b = roots.T
        D = np.maximum((x[:, None] - a) ** 2 + b * b, 1e-250)
        E = np.maximum((1 - a) ** 2 + b * b, 1e-250)
        val = np.log(D / E)
        jac = 2 * np.hstack([(a - x[:, None]) / D - (a - 1) / E, b / D - b / E])
        return val, jac

    n = len(base)
    raw = np.array([[float(a), float(b)] for a, b, _ in base])
    m = np.array([[float(a), float(b)] for a, b, _ in more])
    bx = logs(raw)[0]
    p = np.array([[int(j in row) for row in rows] for j in range(n)], float)
    s = np.array([[int(n + j in row) for row in rows] for j in range(len(m))], float)
    weights = np.vstack([np.ones(len(m)), -np.ones(len(m)), s.T])
    margin = np.minimum((1 - x), 0.5)
    factor = 1.0 / np.minimum(0.03, (1 - x))
    L = np.log((1 + tol) / (1 - tol))

    def objective(z, eps=0.025):
        v, j = logs(z)
        A = (
            np.hstack(
                [
                    -L + eps * L * margin[:, None],
                    eps * L * margin[:, None],
                    bx @ p + eps * L * margin[:, None],
                ]
            )
            + v @ weights.T
        )
        active = A > 0
        ix, mx = np.nonzero(active)
        grad = j[ix] * np.tile(weights[mx], 2)
        return A[active] * factor[ix], grad * factor[ix, None]

    for _ in range(steps):
        e, J = objective(m)
        if not len(e):
            return m

        t = 1e-5
        while t < 1e10:
            delta = np.linalg.solve(J.T @ J + t * np.eye(J.shape[1]), -J.T @ e).reshape((2, -1)).T
            nxt = m + delta
            d, _ = objective(nxt)
            if np.linalg.norm(d) < np.linalg.norm(e):
                m = nxt
                break
            t *= 10
        else:
            return


def slope_factor(p, t):
    """Squared modulus of 1+(p+it)(x-1)."""
    a = p * p + t * t
    return [1 - 2 * p + a, 2 * (p - a), a]


def improve(base, entry, eps, bits, precision):
    z = adjust(base, list(unpack(entry["extra"])), entry["bins"], float(eps))
    if z is None:
        return
    slopes, factors, extra = [], [], []
    for x, y in z:
        u = 1 / (1 - complex(x, abs(y)))
        p, t = [Q(round(v * (1 << 36)), 1 << 36) for v in (u.real, u.imag)]
        if not p and not t:
            return
        h = slope_factor(p, t)
        slopes.append([p, t])
        factors.append(h)
        extra.extend(isolate(h, precision))
    h = scale(product(factors), 1 - eps)
    interval(h, "bernstein", eps)
    pts = base + list(unpack(extra))
    rows = entry["bins"]
    if all(endpoint(pts, row) == 1 for row in rows):
        return dict(
            quotient=h,
            extra=extra,
            bins=rows,
            proposal="adjust",
            slopes=slopes,
            form="bernstein",
            witnesses=[block(pts, row, bits)[2] for row in rows],
        )


def compile_slopes(a, roots, entry, tol):
    """Exact rational linear factors. Only the common scale of a row changes."""
    slopes = []
    for x, y in roots:
        b = (1 - x) ** 2 + y * y
        slopes.append(((1 - x) / b, y / b))
    slopes.extend((number(x), number(y)) for x, y in entry["slopes"])
    quotient = scale(product([slope_factor(p, t) for p, t in slopes[len(roots) :]]), 1 - tol)
    require(quotient == entry["quotient"], "slope identity")
    top = evaluate(a, 1) * (1 - tol)
    factors = []
    for row in entry["bins"]:
        re, im = [Q(1)], [Q(0)]
        for i in row:
            p, t = slopes[i]
            r, s = [1 - p, p], [-t, t]
            re, im = add(mul(re, r), scale(mul(im, s), -1)), add(mul(re, s), mul(im, r))
        d = lcm(*(x.denominator for x in re + im))
        odd = d // (d & -d)
        grid = 1 << (96 + odd.bit_length())
        c = Q(odd * (grid // odd), grid)
        re, im = scale(re, c), scale(im, c)
        _, hi, probe, tree = norm(add(mul(re, re), mul(im, im)), 45)
        require(hi <= 1, "adjusted row")
        top /= c * c
        factors.append(dict(real=re, imag=im, witness=[probe, tree]))
    return dict(multiplier=top, factors=factors, dilation=1, quotient=quotient)
