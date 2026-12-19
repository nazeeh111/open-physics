"""Exact polynomial checks for the cyclic commutator and its cost.

w = (x,y,-x-y), y^2 = 3/2 - x^2 - x*y.
The phase z of a circulant entry has conjugate z^(-1).
We represent sqrt(2)*C and sqrt(2)*K, so all coefficients are rational.
"""

from fractions import Fraction as F


class Poly:
    def __init__(self, terms):
        self.terms = {m: F(c) for m, c in terms.items() if c}

    @staticmethod
    def as_poly(v):
        return v if isinstance(v, Poly) else Poly({(0, 0, 0): v})

    def __add__(self, v):
        out = self.terms.copy()
        for m, c in self.as_poly(v).terms.items():
            out[m] = out.get(m, 0) + c
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -c for k, c in self.terms.items()})

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return v + (-self)

    def __mul__(self, v):
        out = {}

        def put(m, c):
            out[m] = out.get(m, 0) + c

        for (a, b, c), p in self.terms.items():
            for (u, w, h), q in self.as_poly(v).terms.items():
                i, j, k, t = a + u, b + w, c + h, p * q
                if j == 2:
                    put((i, 0, k), F(3, 2) * t)
                    put((i + 2, 0, k), -t)
                    put((i + 1, 1, k), -t)
                else:
                    if j not in (0, 1):
                        raise ArithmeticError("unreduced input")
                    put((i, j, k), t)
        return Poly(out)

    __rmul__ = __mul__

    def conj(self):
        return Poly({(a, b, -c): t for (a, b, c), t in self.terms.items()})

    def __pow__(self, n):
        out = self.as_poly(1)
        for _ in range(n):
            out = out * self
        return out


def zero(value, reason):
    if Poly.as_poly(value).terms:
        raise ArithmeticError(reason)


def verify():
    x, y, z = [Poly({k: 1}) for k in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    w = [x, y, -x - y]
    p = w[0] * w[1] * w[2]
    positions = range(3)
    d = [w[(i + 1) % 3] - w[(i + 2) % 3] for i in positions]
    r = [F(2, 3) * w[i] * d[i] for i in positions]
    s = [4 * (1 - t * t + p * t) for t in w]
    diag = [1 + t * t + 2 * p * t for t in w]
    for t in w:
        zero(t**3 - F(3, 2) * t - p, "cubic")
    zero(sum(w), "trace")
    zero(sum(t * t for t in w) - 3, "quadratic")
    zero(sum(t**4 for t in w) - F(9, 2), "quartic")
    zero(sum(d), "differences")
    zero(sum(t * t for t in d) - 9, "squared gaps")
    zero(sum(w[i] * d[i] for i in positions), "orthogonality")
    zero(sum(r), "r sum")
    zero(sum(t * t for t in r) - 2, "r norm")

    def inner(a, b):
        return sum((2 - w[i] ** 2) * a[i] * b[i] for i in positions)

    zero(inner(w, w) - F(3, 2), "weighted diagonal")
    zero(inner(d, d) - F(27, 2), "weighted difference")
    zero(inner(w, d), "weighted orthogonality")
    zero(sum(s), "centered marker")
    zero(sum(s[i] * w[i] for i in positions), "marker orthogonality")
    zero(sum(v * v for v in s) - 24 * (1 - 2 * p * p), "marker norm")
    zero(sum((v - 2) ** 2 for v in diag) - F(3, 2) - 24 * p * p, "diagonal norm")

    def mat():
        return [[Poly({}) for _ in positions] for _ in positions]

    def prod(a, b, i, j):
        return sum(a[i][k] * b[k][j] for k in positions)

    C = mat()
    K = mat()
    for k in positions:
        i, j = (k + 1) % 3, (k + 2) % 3
        C[i][j], C[j][i] = z, z.conj()
        K[i][j], K[j][i] = r[k] * z, -r[k] * z.conj()
    for i in positions:
        for j in positions:
            zero(K[i][j] + K[j][i].conj(), "skew")
            zero(
                K[i][j] * (w[j] - w[i]) - C[i][j] * (w[i] + w[j] + 2 * p),
                "cancellation",
            )
            twice_M = -3 * prod(K, K, i, j) - prod(K, C, i, j) + prod(C, K, i, j)
            if i == j:
                zero(twice_M - 2 * diag[i], "diagonal cost")
            else:
                k = 3 - i - j
                zero(twice_M - (1 + s[k]) * C[j][i] ** 2, "off-diagonal cost")
    # The unscaled C has tr(C^2)=1. Undo sqrt(2) in the square.
    zero(
        sum(
            (w[i] + w[j]) ** 2 * C[i][j] * C[j][i] for i in positions for j in positions
        )
        - 6,
        "Jordan norm",
    )
    print(
        "Zero polynomial residuals for the two directions, commutator and cost matrix"
    )


if __name__ == "__main__":
    verify()
