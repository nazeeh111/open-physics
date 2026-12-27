"""Rational roundings of the two extremal families."""

from decimal import localcontext
from fractions import Fraction as Q
from functools import lru_cache

import support


def target(m, case, h):
    """Rounded theory input. The reader uses its exact rational roots."""
    k = support.constants(m)
    a, b = k["a"], k["b"]
    if case == "fixed":
        roots = [(-a, support.point(0))] * m
        roots.append((b, support.point(0)))
    else:
        _, d0 = orientation(m, True)
        s, d = orientation(m, False)
        c0, V, U, L, alpha, beta, fee, cD = (
            k[t] for t in ("c0", "V", "U", "L", "al", "be", "fee", "cD")
        )
        val = cD * (fee * s - d + d0)
        if m == 2:
            x = support.root2(val / (2 * c0))
            p = x + s / x
            locations = [support.point(0), p]
            J = c0 * (2 * x - p)
        else:
            x = support.root3(val / (12 * c0))
            p = x + s / (2 * x * x)
            q = 3 * x
            locations = [support.point(0), p, q]
            J = c0 * (q - p)
        z = alpha * (1 + alpha) * U**2 * sum(locations) / (2 * (1 + alpha + beta))
        roots = []
        for i, t in enumerate(locations):
            w = -t
            der = support.point(1)
            for j, y in enumerate(locations):
                if j != i:
                    der *= w + y
            val = cD * d0 + ((2 * J * w) if m == 2 else (3 * J * w * (w + q))) - J * der
            X = (val / der + V * w + z / m) / U
            roots.append(
                (-a + L * h * h * X, L * h * support.root2(t) if i else support.point(0))
            )
        roots.append((b - (1 - b * b) * z * h * h / 2, support.point(0)))

    def number(x):
        grid = 10**36
        left = Q(x.lo * grid, support.S)
        right = Q(x.hi * grid, support.S)
        digit = round(left)
        support.require(round(right) == digit, "ambiguous coordinate rounding")
        return str(Q(digit, grid))

    return dict(tolerance=str(h ** (2 * m)), objects=[[number(x), number(y)] for x, y in roots])


@lru_cache(None)
def orientation(m, outer):
    k = support.constants(m)
    with localcontext() as ctx:
        ctx.prec = 48
        c = support.certify_box(m, outer, k, digits=41)[:9]
    a, d, _ = support.values(-k["a"])
    return support.dot(c, a), support.dot(c, d)
