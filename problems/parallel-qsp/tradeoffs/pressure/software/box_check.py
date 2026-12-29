"""Verify the polynomial inequalities for four complex sites.

Run python3 -BSO box_check.py with CPython 3.12. Standard library only.
All coefficients are rational. Subdivision uses integers throughout.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise
from math import comb, factorial, lcm


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Poly(dict):
    """Power coefficients indexed by exponents of (u, X, Y)."""

    def __init__(self, x=0):
        if isinstance(x, dict):
            super().__init__((k, v) for k, v in x.items() if v)
        else:
            require(type(x) in (int, F), "inexact constant")
            super().__init__({(0, 0, 0): F(x)} if x else {})

    def __add__(self, rhs):
        acc = dict(self)
        for k, v in Poly(rhs).items():
            acc[k] = acc.get(k, 0) + v
        return Poly(acc)

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, lhs):
        return (-self) + lhs

    def __mul__(self, rhs):
        acc = {}
        for (i, j, k), a in self.items():
            for (ell, m, n), b in Poly(rhs).items():
                key = i + ell, j + m, k + n
                acc[key] = acc.get(key, 0) + a * b
        return Poly(acc)

    __rmul__ = __mul__

    def __pow__(self, d):
        require(type(d) is int and d >= 0, "invalid power")
        y = Poly(1)
        for _ in range(d):
            y *= self
        return y


def inequalities():
    """Build the polynomial tests in (u, X_0, Y_0).

    L, V, Z and B are L, V_0, Z_0 and B' in the article.
    The variables h and g are the scaled values J*h and J*g.
    """
    u, X, Y = (Poly({tuple(int(j == i) for j in range(3)): F(1)}) for i in range(3))
    J = 21 + 4 * u - 12 * u**2
    b, d = 15 - 12 * u**2, 6 + 4 * u
    A, B = 2 * u - 1, 1 - F(2, 3) * u
    D = 1 + 4 * u - 4 * u**2
    L, V = D * X, D * Y
    Z = u**2 * (F(8, 9) * b**2 * X + 4 * Y)
    H = b * d * L - V - Z
    # Diagonal of the multiplication matrix for W, squared off-diagonal
    # entries in positions 12, 13, 23 and product of the unsquared entries.
    p = 2 * u * V
    q = F(4, 3) * b**2 * u * L + A * Z + p
    r = A * (Z + d**2 * L) + B * b * d * L + V
    W = A * d + F(4, 3) * u * b
    t, v, w = F(16, 9) * b**2 * u**2 * L * V, A**2 * Z * V, Z * L * W**2
    cross = F(4, 3) * b * u * A * Z * L * V * W
    trace = p + q + r
    pair = p * q + q * r + r * p - t - v - w
    det = p * q * r + 2 * cross - p * w - q * v - r * t
    c2 = (A * J + B * b) * J * L + 2 * H + 3 * V
    c4 = pair + 4 * u * V * (-(A * J + 3 * B * b) * d * L + H)
    h = (A * J + 2 * B * b) * (b * d * L - Z) + B * b * V
    g = V * (
        (-(A**2) * d + A * J + 2 * B * b) * H
        + (3 * A * d + J) * V
        - d * B * b * (2 * A * J + 3 * B * b) * L
    )
    delta = c2 - c4
    # A positive entry in the first group excludes the box.
    exclusions = [
        trace - 3,
        2 * trace - pair - 3,
        trace - pair + det - 1,
        p - 1,
        q - 1,
        r - 1,
        t - (1 - p) * (1 - q),
        v - (1 - p) * (1 - r),
        w - (1 - q) * (1 - r),
    ]
    # Last eleven entries are Bernstein coefficients in omega. Double
    # the entire quadratic and triple the cubics to avoid fractions.
    tests = [
        J + h + g,
        2 * (J + g * delta - h),
        J + g + J * delta - 2 * h,
        2 * (g - h),
        3 * (-1 + c4 - 4 * u * L * g * (J - g)),
        -1 + c2 + c4 - 4 * u * L * J * (J - g),
        1 + c2,
        Poly(3),
        3 * (4 * u * L * (J - g) * (J - 2 * g) - 1 - delta),
        -4 * u * L * J * (J - g) - 3 - delta,
        Poly(-3),
        Poly(-3),
    ]
    require(all(j + k == 1 for i, j, k in trace), "nonlinear trace")
    tx = Poly({(i, 0, 0): a for (i, j, k), a in trace.items() if j == 1}) - 15
    ty = Poly({(i, 0, 0): a for (i, j, k), a in trace.items() if k == 1}) - 1
    return [tx, ty, J], exclusions + tests


def halves(p):
    """Return Bernstein coefficients on the halves, each scaled by 2**degree."""
    require(len(p) > 0, "empty Bernstein row")
    a, b = [], []
    while p:
        a.append(p[0] << (len(p) - 1))
        b.append(p[-1] << (len(p) - 1))
        p = [x + y for x, y in pairwise(p)]
    return a, b[::-1]


def power_to_u(polys):
    """Convert the u powers and leave the other two variables in power form.

    Substitute u = (151/125) z, X_0 = x/5, Y_0 = 3y, with z,x,y in [0,1].
    Return pairs ((polynomial index, x degree, y degree), Bernstein row).
    The common positive multiplier is L * 5**nx * 125**nu * nu!.
    """
    require(
        bool(polys) and all(isinstance(p, Poly) and p for p in polys),
        "missing or zero polynomial",
    )
    for p in polys:
        for key, value in p.items():
            require(
                len(key) == 3 and all(type(k) is int and k >= 0 for k in key),
                "invalid exponents",
            )
            require(type(value) in (int, F), "inexact coefficient")
    nu, nx = (max(k[j] for p in polys for k in p) for j in range(2))
    L = lcm(*(a.denominator for p in polys for a in p.values()))
    factors = [
        151**i * 125 ** (nu - i) * factorial(i) * factorial(nu - i) for i in range(nu + 1)
    ]
    data = []
    for index, poly in enumerate(polys):
        rows = {}
        for (i, j, k), a in poly.items():
            require((a * L).denominator == 1, "denominator not cleared")
            coeff = int(a * L) * 5 ** (nx - j) * 3**k * factors[i]
            row = rows.setdefault((index, j, k), [0] * (nu + 1))
            for ell in range(i, nu + 1):
                row[ell] += coeff * comb(ell, i)
        data.extend(rows.items())
    return data


def check_trace(bounds):
    """Require T_X >= 15, T_Y >= 1 and J > 0, including both endpoints."""
    require(len(bounds) == 3, "trace test count")
    for (i, j, k), row in power_to_u(bounds):
        require(j == k == 0, "trace bound has extra variables")
        require(min(row) > 0 if i == 2 else min(row) >= 0, "unproved trace bound or J")


def split_u(data):
    left, right = [], []
    for key, v in data:
        a, b = halves(v)
        left.append((key, a))
        right.append((key, b))
    return left, right


def positive_piece(coeffs, remaining=6):
    """On each closed subinterval some entire Bernstein row must be positive."""
    require(len(coeffs) == 11, "wrong number of parameter coefficients")
    rows = coeffs[:3], coeffs[3:7], coeffs[7:]
    if any(min(row) > 0 for row in rows):
        return True
    # With no positive lower witness at one end, splitting cannot help.
    if remaining <= 0 or any(max(row[i] for row in rows) <= 0 for i in (0, -1)):
        return False
    a, b = halves(rows[0])
    c, d = halves(rows[1])
    e, f = halves(rows[2])
    return positive_piece(a + c + e, remaining - 1) and positive_piece(b + d + f, remaining - 1)


def square(data, max_depth, stats):
    """Cover the unit square at fixed u interval or return False for refinement."""
    rows = [[] for _ in range(21)]
    for (index, j, k), coeffs in data:
        require(j + k <= 5, "total degree in the square exceeds five")
        value = min(coeffs)
        if value:
            rows[index].append((j, k, value))
    scale = 1 << max_depth
    powers = [scale**i for i in range(6)]

    def monomials(x, y):
        # For a rational point (x/scale,y/scale), clear scale**5.
        return [[x**i * y**j * powers[5 - i - j] for j in range(6 - i)] for i in range(6)]

    def box(x0, x1, y0, y1, depth):
        stats["boxes"] += 1
        pos = monomials(x0, y0)
        neg = monomials(x1, y1)

        def low(row):
            return sum(c * (pos if c > 0 else neg)[i][j] for i, j, c in row)

        # The first nine tests exclude infeasible points. Otherwise prove
        # both the endpoint comparison and the interior alternative.
        if any(low(row) > 0 for row in rows[:9]):
            return True
        if low(rows[9]) > 0 and positive_piece([low(row) for row in rows[10:]]):
            return True
        if depth >= max_depth:
            return False
        xm, ym = (x0 + x1) // 2, (y0 + y1) // 2
        return (
            box(x0, xm, y0, ym, depth + 1)
            and box(xm, x1, y0, ym, depth + 1)
            and box(x0, xm, ym, y1, depth + 1)
            and box(xm, x1, ym, y1, depth + 1)
        )

    return box(0, scale, 0, scale, 0)


def verify(bounds, body, depth_limit=16):
    """Check a full cover, failing on any unresolved interval."""
    check_trace(bounds)
    require(len(body) == 21, "box test count")
    require(type(depth_limit) is int and 4 <= depth_limit <= 16, "invalid subdivision limit")
    stats = Counter()
    right = 0

    def visit(data, depth, start):
        nonlocal right
        if depth >= 4 and square(data, min(15, depth + 3), stats):
            length = 1 << (depth_limit - depth)
            require(start * length == right, "intervals are not consecutive")
            right += length
            stats["accepted"] += 1
            stats["max_u_depth"] = max(depth, stats["max_u_depth"])
            return
        require(
            depth < depth_limit,
            f"unproved interval {start}/{1 << depth} to {start + 1}/{1 << depth} in normalized u",
        )
        left_half, right_half = split_u(data)
        visit(left_half, depth + 1, 2 * start)
        visit(right_half, depth + 1, 2 * start + 1)

    visit(power_to_u(body), 0, 0)
    require(right == 1 << depth_limit, "incomplete interval cover")
    return stats


if __name__ == "__main__":
    result = verify(*inequalities())
    print("Verified the trace bounds, J > 0 and both strict sign tests.")
    print(
        f"Box visits {result['boxes']}, accepted u intervals {result['accepted']}, "
        f"maximum u depth {result['max_u_depth']}."
    )
