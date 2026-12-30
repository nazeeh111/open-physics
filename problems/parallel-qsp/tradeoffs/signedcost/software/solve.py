"""Construct a signed approximation with an exact checkable identity.

Run with a JSON request and a new output file. The decimal solve only
suggests a split and a dual functional. The separate checker validates
both and proves the claimed gap with exact integers and fractions.
"""

from argparse import ArgumentParser
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from json import dumps
from math import isqrt
from pathlib import Path

import verify

BITS = 104
UNIT = 1 << BITS


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def decimal(x):
    return D(x.numerator) / x.denominator


def dyadic(x):
    return F(int(x * UNIT), UNIT)


def direction(point, objective, barrier):
    """Newton step for a log determinant barrier, stored in three bands."""
    n = len(point)
    h = [[D(0)] * 3 for _ in range(n)]
    rhs = [v / barrier for v in objective]
    for j in range(0, n - 1, 2):
        x, y, z = point[j : j + 3]
        for sign in (1, -1):
            p, q = 1 + sign * x, 1 + sign * z
            det = p * q - y * y
            require(p > 0 and q > 0 and det > 0, "barrier boundary reached")
            g = [sign * q / det, -2 * y / det, sign * p / det]
            for a in range(3):
                rhs[j + a] += g[a]
                for b in range(a, 3):
                    h[j + a][b - a] += g[a] * g[b]
            h[j][2] -= 1 / det
            h[j + 1][0] += 2 / det
    gradient = rhs.copy()
    for j in range(n):
        pivot = h[j][0]
        require(pivot > 0, "loss of positive definiteness")
        end = min(n, j + 3)
        for a in range(j + 1, end):
            f = h[j][a - j] / pivot
            rhs[a] -= f * rhs[j]
            for b in range(a, end):
                h[a][b - a] -= f * h[j][b - j]
    for j in reversed(range(n)):
        for a in range(j + 1, min(n, j + 3)):
            rhs[j] -= h[j][a - j] * rhs[a]
        rhs[j] /= h[j][0]
    return rhs, sum(x * y for x, y in zip(rhs, gradient))


def center(objective):
    """Follow the interior path. The decrement controls damping only."""
    point = [D(0)] * len(objective)
    for bits in range(0, 65, 4):
        mu = D(1) / (1 << bits)
        cutoff = D("1e-48") if bits == 64 else D("0.01")
        for _ in range(128):
            step, dec2 = direction(point, objective, mu)
            if dec2 <= cutoff:
                break
            t = D(1) if dec2 < D("0.09") else 1 / (1 + dec2.sqrt())
            point = [x + t * dx for x, dx in zip(point, step)]
        else:
            raise ArithmeticError("Newton safeguard reached")
    return point, mu


def choose_split(r):
    """Approximate internal diagonal choices and an inward-rounded dual."""
    k = (len(r) - 1) // 2
    scale = max(map(abs, r))
    objective = [
        decimal(abs(v) / scale if j % 2 else v / scale) for j, v in enumerate(r)
    ]
    y, mu = center(objective)
    split = []
    for j in range(0, 2 * k - 2, 2):
        x, b, z = y[j : j + 3]
        left = (1 - x) / ((1 - x) * (1 - z) - b * b)
        right = (1 + x) / ((1 + x) * (1 + z) - b * b)
        split.append(scale * dyadic(mu * (left - right)))
    split.append(r[-1])
    guard = F(UNIT - 8, UNIT)
    dual = []
    for j, raw in enumerate(y):
        t = dyadic(raw) * guard
        if j % 2:
            t = (1 + max(0, t)) * ((r[j] > 0) - (r[j] < 0))
        dual.append(t)
    return split, dual


def rank_one(terms, m, weight, intercept, slope):
    z = abs(intercept) + abs(slope)
    if weight and z:
        terms.append([m, str(weight * z * z), str(slope / z), str(intercept / z)])


def positive_block(terms, m, sign, u, v, w):
    """Split a positive matrix [[u,v],[v,w]] without sign cancellation."""
    require(min(u, w) >= 0 and u * w >= v * v, "indefinite positive block")
    if u:
        rank_one(terms, m, sign * u, F(1), v / u)
        w -= v * v / u
    rank_one(terms, m, sign * w, F(0), F(1))


def block(terms, m, u, b, v):
    """Exact dyadic upper enclosure of the two eigenvalue formula."""
    t, d = u + v, u - v
    rad = b * b + d * d
    root = isqrt((rad.numerator * UNIT**2) // rad.denominator)
    if root * root * rad.denominator < rad.numerator * UNIT**2:
        root += 1
    length = max(abs(t), F(root, UNIT))
    if length:
        for sign in (1, -1):
            factor = (length + sign * t) / (4 * length)
            positive_block(
                terms,
                m,
                sign,
                factor * (length + sign * d),
                factor * sign * b,
                factor * (length - sign * d),
            )


def create(request):
    r, delta = verify.target(request)
    k = (len(r) - 1) // 2
    if 2 * delta >= 1:
        s = [1 - delta] + [F(0)] * (2 * k)
    else:
        s = [(1 - 2 * delta) * v for v in r]
        s[0] += delta
    terms = []
    if not any(s[1::2]):
        dual = [(v > 0) - (v < 0) for v in s]
        if s[0]:
            terms.append([1, str(s[0]), "0", "1"])
        for m in range(1, k + 1):
            if s[2 * m]:
                terms.append([m, str(s[2 * m]), "1", "0"])
    else:
        with localcontext() as ctx:
            ctx.prec = 104
            split, dual = choose_split(s)
        last = F(0)
        for m, v in enumerate(split, 1):
            block(terms, m, s[2 * m - 2] - last, s[2 * m - 1], v)
            last = v
    certificate = {
        "scheme": verify.VERSION,
        "request": request,
        "terms": terms,
        "dual": list(map(str, dual)),
    }
    verify.check(certificate, request)
    return certificate


def save(path, doc):
    verify.check(doc)
    path = Path(path)
    text = dumps(doc, indent=2, sort_keys=True, allow_nan=False) + "\n"
    with path.open("x", encoding="ascii", newline="\n") as handle:
        handle.write(text)
    readback = verify.read(path)
    require(doc == readback, "readback differs")
    return verify.check(readback, doc["request"])


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("request")
    parser.add_argument("output")
    args = parser.parse_args()
    try:
        request = verify.read(args.request)
        doc = create(request)
        verify.show(save(args.output, doc))
    except (ValueError, ArithmeticError, OSError, RecursionError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
