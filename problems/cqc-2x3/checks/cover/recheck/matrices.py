"""Direct exact Q[omega] substitutions into B/C. No ancillary Python imports.
Run python3 -I -B scratch/final_analytic/matrices.py from review1.
"""

if not __debug__:
    raise RuntimeError("Run these tests without Python optimization")

import gzip, json
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import lcm
from pathlib import Path

R = range(3)
IDX = range(9)


def read(filename):
    return json.loads(
        gzip.decompress(
            (Path(__file__).resolve().parent.parent / filename).read_bytes()
        )
    )


class Z:
    """a + b omega with omega^2 = -1-omega."""

    def __init__(self, a=0, b=0):
        self.a, self.b = a, b

    def __add__(self, z):
        if isinstance(z, Z):
            return Z(self.a + z.a, self.b + z.b)
        return Z(self.a + z, self.b)

    __radd__ = __add__

    def __mul__(self, z):
        if isinstance(z, Z):
            a, b, c, d = self.a, self.b, z.a, z.b
            return Z(a * c - b * d, a * d + b * c - b * d)
        return Z(self.a * z, self.b * z)

    __rmul__ = __mul__

    def star(self):
        return Z(self.a - self.b, -self.b)

    def real(self):
        return self.a - F(self.b, 2)

    def q(self):
        assert not self.b
        return self.a

    def __eq__(self, z):
        return isinstance(z, Z) and (self.a, self.b) == (z.a, z.b)


unit = (Z(1), Z(0, 1), Z(-1, -1))


class M:
    def __init__(self, rows):
        self.x = tuple(
            tuple(v if isinstance(v, Z) else Z(v) for v in row) for row in rows
        )

    def __add__(self, Y):
        return M([[self.x[i][j] + Y.x[i][j] for j in R] for i in R])

    def __sub__(self, Y):
        return self + Y * (-1)

    def __mul__(self, Y):
        if isinstance(Y, M):
            return M([[sum(self.x[i][k] * Y.x[k][j] for k in R) for j in R] for i in R])
        return M([[v * Y for v in row] for row in self.x])

    __rmul__ = __mul__

    def star(self):
        return M([[self.x[j][i].star() for j in R] for i in R])

    def tr(self):
        return sum(self.x[i][i] for i in R) * F(1, 3)

    def __eq__(self, Y):
        return self.x == Y.x


def diag(t):
    return M([[t[i] if i == j else 0 for j in R] for i in R])


def jordan(A, B):
    return (A * B + B * A) * F(1, 2)


Id = diag([1] * 3)
F0 = M([[unit[i * j % 3] for j in R] for i in R])


def fourier(t):
    return F0 * diag(t) * F0.star() * F(1, 3)


def weyl(k):
    a, b = divmod(k, 3)
    return M(
        [[unit[(a * b + b * i) % 3] if i == (j + a) % 3 else 0 for j in R] for i in R]
    )


W = list(map(weyl, IDX))


def coeffs(A, modes):
    values = [(W[i].star() * A).tr() for i in modes]
    test = Id * 0
    for i, w in zip(modes, values):
        test = test + W[i] * w
    assert test == A
    return values


class Case:
    def __init__(self, T, a, b, x, z):
        assert T == T.star()
        self.T = T
        self.c = (T * T).tr().q()
        self.a0, self.b0 = map(lambda u: tuple(map(F, u)), (a, b))
        self.A = diag(self.a0) - self.avg(diag(self.a0)) * Id
        self.B = fourier(self.b0) - self.avg(fourier(self.b0)) * Id
        self.x, self.z = F(x), F(z)
        assert self.avg(self.A) == self.avg(self.B) == 0
        assert all(-2 <= m - self.avg(fourier(self.b0)) <= F(".01") for m in self.b0)
        self.t = coeffs(T, IDX)
        self.a = coeffs(self.A, [0, 1, 2])
        self.b = coeffs(self.B, [0, 3, 6])

    def avg(self, M):
        return (self.T * self.T * M).tr().q() / self.c

    def gamma(self, A, B):
        return (
            self.avg(jordan(A, B)) + 2 * (self.T * A * self.T * B).tr().q() / self.c
        ) / 3

    def skew(self, A):
        return self.avg(A * A) - (self.T * A * self.T * A).tr().q() / self.c

    def phi(self, A, B, x, z, i):
        l = 1 + F(".025") * (i % 2)
        gamma = F(".0087") * (i // 2)
        c = l / 3 + (2 - l) * gamma
        e = F(".0195") * gamma / F(".0087")
        E = z * A
        P = x * B
        J = F(".094") * jordan(A, B) + F(".193") * E + F(".204") * P
        J0 = J - gamma * E
        return (
            2 * self.gamma(B, jordan(A, J))
            + 2 * l * self.gamma(P, J)
            + 2 * self.avg(jordan(E, J))
            + 2 * c * self.gamma(P, E)
            - F("1.4") * self.avg(J * J)
            - e * self.avg(E * E)
            - F(60, 17) * self.avg(J0 * J0)
        )

    def small(self, i, j):
        A, B, x, z = self.A, self.B, self.x, self.z
        return (self.phi(A, B, x, z, i) + self.phi(B, A, z, x, j)) / 2 + (
            F("4.85") * (z * z * self.skew(A) + x * x * self.skew(B))
            + F(".099")
            * ((B * B).tr().q() * self.skew(A) + (A * A).tr().q() * self.skew(B))
            - F(".0005") * (z * z * self.avg(A * A) + x * x * self.avg(B * B))
        )

    def cap(self, d):
        A, B = self.A, self.B
        P = A - F(".07") * jordan(A, B) - B
        return (
            F("1.114") * self.avg(A * A)
            + 30 * self.avg(B * B)
            + 2 * d * self.avg(jordan(A, B))
            + F(".015") * (A * A).tr().q() * self.skew(B)
            - self.gamma(P, P)
        )

    def signs(self):
        for a, b in product((1, -1), repeat=2):
            yield (
                [self.t[(a * (i % 3)) % 3 + 3 * ((b * (i // 3)) % 3)] for i in IDX],
                [self.a[(a * i) % 3] for i in R],
                [self.b[(b * i) % 3] for i in R],
            )


def frequency(*indices):
    return (sum(v % 3 for v in indices) % 3) + 3 * (sum(v // 3 for v in indices) % 3)


def form(g, V, den):
    """Upper triangle evaluated over exact integers after clearing column denominators."""
    d = lcm(*(q.denominator for v in V for q in (v.a, v.b)))
    X = [(int(v.a * d), int(v.b * d)) for v in V]
    assert len(g) == len(X)
    n = 0
    for i, (a, b) in enumerate(X):
        row = g[i]
        assert len(row) == len(X) - i
        n += row[0] * (a * a - a * b + b * b)
        h, k = 2 * a - b, 2 * b - a
        n += sum(q * (h * c + k * f) for q, (c, f) in zip(row[1:], X[i + 1 :]))
    return F(n, d * d * den)


def Bblocks(case):
    modes = [(i, 0) for i in (1, 2, 3)] + [(0, j) for j in (1, 2, 3)]
    modes += [(i, j) for j in (1, 2, 3) for i in (1, 2, 3)]
    frequencies = (0, 0, 1, 2), (0, 0, 3, 6)
    for t, a, b in case.signs():
        V = [[] for _ in IDX]
        C = [Z(case.x)] + a
        D = [Z(case.z)] + b
        for i, j in combinations_with_replacement(IDX, 2):
            for p, q in modes:
                w = frequency(i, j, frequencies[0][p], frequencies[1][q])
                if w in (0, 1, 3, 4):
                    V[w].append(t[i] * t[j] * C[p] * D[q])
        assert all(len(V[i]) == 75 for i in (0, 1, 3, 4))
        yield [V[i] for i in (0, 1, 3, 4)]


def Btest(case, data):
    columns = list(Bblocks(case))
    assert set(data) == {str(i) + str(j) for i in range(4) for j in range(i + 1)}
    positive = []
    for name, blocks in sorted(data.items()):
        i, j = map(int, name)
        value = 0
        for Vs in columns:
            value += sum(
                m * form(g[1:], v, g[0]) for g, v, m in zip(blocks, Vs, (1, 2, 2, 4))
            )
        value /= 4 * case.c**2
        assert case.small(i, j) == value >= 0
        positive.append(value)
    return min(positive), max(positive), case.small(3, 0) - case.small(0, 3)


def Cblocks(case, alpha, beta):
    weights = (0, 1, 2, 0, 3, 6)
    for t, a, b in case.signs():
        S = [u * (1 / alpha) for u in a] + [v * (1 / beta) for v in b]
        V = [[] for _ in IDX]
        for n in (1, 2):
            for y in combinations_with_replacement(range(6), n):
                if n == 2 and y[1] < 3:
                    continue
                p = S[y[0]] if n == 1 else S[y[0]] * S[y[1]]
                for i, j in combinations_with_replacement(IDX, 2):
                    w = frequency(i, j, *(weights[k] for k in y))
                    V[w].append(t[i] * t[j] * p)
        assert all(len(column) == 105 for column in V)
        yield V, b


def Ctest(case, data, d):
    alpha, beta, weight = [F(v, 10**8) for v in data["scales"]]
    assert data["bounds"] == [99500000, 500000]
    den = data["den"]

    def evaluate(i, column):
        L, H = data["forms"][i]
        q = form(H, [sum(column[j] * x for j, x in row) for row in L], den)
        assert q >= 0
        return q

    result = 0
    for V, b in Cblocks(case, alpha, beta):
        result += sum(
            m * evaluate(i, V[w])
            for i, (w, m) in enumerate(zip((0, 1, 3, 4), (1, 2, 2, 4)))
        )
        # Under Weyl conjugation a pure-frequency column changes by one phase.
        # The mixed columns with a common low digit need only the relative phase on the high digit.
        for h in R:
            lam = sum(b[j] * unit[(h * j) % 3] for j in R).q()
            assert -2 <= lam <= F(".01")
            for i in R:
                col = [q * unit[(h * j) % 3] for j in R for q in V[i + 3 * j][:30]]
                result += (
                    weight * (lam + 2) * (F(".01") - lam) * evaluate(i + 4, col) / 3
                )
    result /= 4 * case.c**2
    assert result == case.cap(d) >= 0
    return result


def main():
    T = M([[8, Z(2, 1), Z(0, 2)], [Z(1, -1), 7, Z(-1, 2)], [Z(-2, -2), Z(-3, -2), 9]])
    S = M([[0, 0, 0], [0, 4, Z(1, 2)], [0, Z(-1, -2), 5]])
    cases = [
        (
            "complex full rank",
            Case(T, ["1", "-2", "3"], ["-.003", ".006", ".001"], ".14", "-.2"),
        ),
        (
            "rank two zero column",
            Case(S, ["2", "2", "-3"], ["-.0045", ".004", ".004"], "0", ".2"),
        ),
        (
            "cap boundary eigenvalues",
            Case(
                fourier([1, 10, 10]),
                ["-.5", "1.2", "3"],
                ["-2", ".01", ".01"],
                ".16",
                "0",
            ),
        ),
    ]
    small = read("small.gz")
    cap = [read("endpoints/H00.gz"), read("endpoints/H01.gz")]
    for i, (name, case) in enumerate(cases):
        lo, hi, exchange = Btest(case, small)
        h, l = [Ctest(case, f, d) for f, d in zip(cap, (F(".05"), F(0)))]
        assert h - l == case.avg(jordan(case.A, case.B)) / 10
        if not i:
            assert exchange and h - l and case.skew(case.B) > 0
        print(
            name,
            "10 B identities exact, range",
            float(lo),
            float(hi),
            "exchange sensitivity",
            float(exchange),
            "2 C identities exact, range",
            float(min(h, l)),
            float(max(h, l)),
            "d sensitivity",
            float(h - l),
            flush=True,
        )


if __name__ == "__main__":
    main()
