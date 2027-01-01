"""Certify the asymmetric three-projection equilibrium by rational interval bounds."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import floor


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


@cache
def logarithm(x):
    """Rational atanh expansion with a geometric error bound."""
    need(x > 0, "non-positive log")
    if x == 1:
        return Q(0), Q(0)
    if x < 1:
        a, b = logarithm(1 / x)
        return -b, -a
    m = 0
    while x > 2:
        x /= 2
        m += 1
    y = (x - 1) / (x + 1)
    z = y
    total = Q()
    for k in range(1, 47, 2):
        total += 2 * z / k
        z *= y * y
    lo = total
    hi = total + 2 * z / (1 - y * y)
    if m:
        a, b = logarithm(Q(2))
        lo += m * a
        hi += m * b
    d = 10**21
    return Q(floor(lo * d), d), Q(-floor(-hi * d), d)


def box(x):
    return x if isinstance(x, I) else I(Q(x), Q(x))


@dataclass(frozen=True)
class I:
    a: Q
    b: Q

    def __post_init__(self):
        need(self.a <= self.b, "invalid interval")

    def __neg__(self):
        return I(-self.b, -self.a)

    def __add__(self, z):
        z = box(z)
        return I(self.a + z.a, self.b + z.b)

    __radd__ = __add__

    def __sub__(self, z):
        return self + -box(z)

    def __rsub__(self, z):
        return box(z) + (-self)

    def __mul__(self, z):
        z = box(z)
        terms = [u * v for u in (self.a, self.b) for v in (z.a, z.b)]
        return I(min(terms), max(terms))

    __rmul__ = __mul__

    def __truediv__(self, z):
        z = box(z)
        need(z.a * z.b > 0, "division through zero")
        return self * I(1 / z.b, 1 / z.a)

    def log(self):
        return I(logarithm(self.a)[0], logarithm(self.b)[1])

    def mid(self):
        return (self.a + self.b) / 2

    def magnitude(self):
        return max(abs(self.a), abs(self.b))

    def within(self, a, b):
        return Q(a) < self.a and self.b < Q(b)


center = tuple(
    map(
        Q,
        (
            "0.90956321104602",
            "-0.45132778954483",
            "0.66586436013592",
            "0.56704219348249",
            "0.36152506056038",
        ),
    )
)


def raw(X):
    a, b, c, t, r = X
    heights = (Q(1, 10), Q(1, 10), Q(3, 10))

    def values(x):
        logs = []
        first = []
        second = []
        for site, h in zip((a, b, c), heights, strict=True):
            y = x - site
            sq = y * y + h * h
            logs.append(sq.log())
            first.append(2 * y / sq)
            second.append(2 * (h * h - y * y) / (sq * sq))
        return logs, first, second

    base, u, v = values(t)
    F = [None] * 5
    J = [[box(0) for _ in range(5)] for _ in range(5)]
    F[4] = r * u[0] + u[1]
    J[4] = [-r * v[0], -v[1], box(0), r * v[0] + v[1], u[0]]
    aux = []
    for i, e in enumerate((1, -1)):
        logs, w, _ = values(e)
        h = 1 - i
        A, B, N = d = [logs[j] - base[j] for j in range(3)]
        F[i] = -r * A - B
        F[i + 2] = d[h] - N
        J[i] = [r * (w[0] - u[0]), w[1] - u[1], box(0), F[4], -A]
        J[i + 2][h] = u[h] - w[h]
        J[i + 2][2] = w[2] - u[2]
        J[i + 2][3] = u[2] - u[h]
        aux.append(
            [
                d[h],
                d[i],
                e * (r * w[0] + w[1]),
                e * (w[2] - w[h]),
                e * u[h],
                e * (u[h] - u[2]),
                u[2] - w[2],
            ]
        )
    return F, J, aux


def inverse(M):
    n = len(M)
    rows = [
        [x.mid() for x in row] + [Q(int(i == j)) for j in range(n)] for i, row in enumerate(M)
    ]
    for i in range(n):
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [a - rows[j][i] * b for a, b in zip(rows[j], rows[i], strict=True)]
    return [[Q(round(10**7 * v), 10**7) for v in row[n:]] for row in rows]


def verify():
    radius = Q(1, 10**9)
    point = [box(x) for x in center]
    X = [I(x - radius, x + radius) for x in center]
    residual, J0, _ = raw(point)
    R = inverse(J0)
    matrix = [
        [2132236, 16554, -195517, 1265302, 761036],
        [1002259, -1518856, -336650, 2178653, 1310385],
        [1619072, 152906, 1476551, 2666079, 490304],
        [2330000, -15689, -604787, 3913924, 852700],
        [-638297, -494751, 457493, -2960696, -1780757],
    ]
    need(R == [[Q(i, 10**7) for i in row] for row in matrix], "displayed matrix mismatch")
    print("Preconditioner in units of 10^-7")
    for row in R:
        print(*(int(v * 10**7) for v in row))
    _, J, A = raw(X)

    def dot(row, arr):
        return sum(x * y for x, y in zip(row, arr, strict=True))

    norm = max(
        sum(
            (int(i == j) - dot(row, col)).magnitude()
            for j, col in enumerate(zip(*J, strict=True))
        )
        for i, row in enumerate(R)
    )
    defect = max(dot(row, residual).magnitude() for row in R)
    print("Jacobian contraction and central defect", float(norm), float(defect))
    need(norm < Q(1, 1000) and defect < Q(1, 10**12), "no contraction")
    need(J[4][3].within(-7, -6), "curvature")
    for side, row in enumerate(A):
        print("side", side, [float(v.mid()) for v in row])
        need(row[0].a > Q(1, 2) and row[1].b < -Q(1, 2), "endpoint levels")
        need(row[2].a > 3 and row[3].a > 0, "endpoint signs")
        need(row[4].a > 1 and row[5].a > 3, "middle signs")
        need(row[6].b < -Q(3, 4), "encoding direction")

    G = [[J[i][j] - J[i][3] * J[4][j] / J[4][3] for j in range(3)] for i in range(4)]
    T = [[12 * G[i][j] + G[i + 2][j] for j in range(3)] for i in range(2)]
    det = T[0][0] * T[1][1] - T[0][1] * T[1][0]
    vals = [A[i][0] - T[i][2] * Q(1, 10) for i in range(2)]
    d = [
        (vals[0] * T[1][1] - vals[1] * T[0][1]) / det,
        (T[0][0] * vals[1] - T[1][0] * vals[0]) / det,
        box(Q(1, 10)),
    ]
    prices = [dot(row, d) for row in G]
    print("det", float(det.mid()), "offset", [float(v.mid()) for v in d])
    print("four margins", [float(v.mid()) for v in prices])
    need(det.b < -1000, "singular calibration")
    need(min(v.a for v in prices) > Q(1, 100), "insufficient margins")
    for x, n in zip(prices, (11, 276, 566, 38), strict=True):
        need(x.within(Q(n, 1000), Q(n + 1, 1000)), "displayed interval")
    print("Verified all rational interval inequalities.")


if __name__ == "__main__":
    verify()
