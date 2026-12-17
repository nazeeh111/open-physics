"""Exact rank and measurement checks over Q(i, sqrt(3), sqrt(11))."""

from fractions import Fraction as f
from itertools import product


def require(test, why):
    if not test:
        raise ValueError(why)


class K:
    """Basis bits indicate i, sqrt(3) and sqrt(11) in increasing order."""

    def __init__(self, n):
        if isinstance(n, dict):
            self.data = {key: f(x) for key, x in n.items() if x}
        elif isinstance(n, K):
            self.data = n.data
        else:
            self.data = {0: f(n)} if n else {}

    def __mul__(self, other):
        if not isinstance(other, K):
            other = K(other)
        d = {}
        for k, v in self.data.items():
            for j, w in other.data.items():
                common = j & k
                coeff = (
                    (-1 if common & 1 else 1)
                    * (3 if common & 2 else 1)
                    * (11 if common & 4 else 1)
                )
                d[k ^ j] = d.get(k ^ j, 0) + v * w * coeff
        return K(d)

    __rmul__ = __mul__

    def __add__(self, other):
        if not isinstance(other, K):
            other = K(other)
        d = self.data.copy()
        for k, v in other.data.items():
            d[k] = d.get(k, 0) + v
        return K(d)

    __radd__ = __add__

    def conjugate(self):
        return K({k: (-v if k & 1 else v) for k, v in self.data.items()})

    def __neg__(self):
        return K({k: -v for k, v in self.data.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __eq__(self, other):
        return self.data == K(other).data

    def rational(self):
        require(not self.data.keys() - {0}, "not self.data.keys() - {0}")
        return self.data.get(0, f(0))

    def __repr__(self):
        return str(self.data)


def mat(n, fun):
    return [[K(fun(i, j)) for j in range(n)] for i in range(n)]


def adj(A):
    return mat(len(A), lambda i, j: A[j][i].conjugate())


def mul(A, B):
    n = len(A)
    return mat(n, lambda i, j: sum(A[i][k] * B[k][j] for k in range(n)))


def lin(*terms):
    n = len(terms[0][1])
    return mat(n, lambda i, j: sum(m[i][j] * x for x, m in terms))


def scale(a, M):
    return lin((a, M))


def ten(A, B):
    k = len(B)
    return mat(len(A) * k, lambda i, j: A[i // k][j // k] * B[i % k][j % k])


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def inner(A, B):
    n = len(A)
    return sum(A[i][j] * B[j][i] for i in range(n) for j in range(n)).rational()


def partial(rho):
    return (
        mat(2, lambda i, j: sum(rho[3 * i + k][3 * j + k] for k in range(3))),
        mat(3, lambda i, j: sum(rho[3 * k + i][3 * k + j] for k in range(2))),
    )


i = K({1: 1})
r3 = K({2: 1})
r11 = K({4: 1})
o = (-1 + i * r3) * f(1, 2)
powers = [K(1), o, o * o]
require(o * o * o == 1 and o + o * o == -1, "o * o * o == 1 and o + o * o == -1")
I = mat(2, lambda i, j: i == j)
J = mat(3, lambda i, j: i == j)
X = mat(2, lambda i, j: i != j)
Z = mat(2, lambda i, j: (1 - 2 * i) * (i == j))
Y = scale(i, mul(X, Z))
require(mul(Y, Y) == I and Y == adj(Y), "mul(Y, Y) == I and Y == adj(Y)")
Q = [mat(3, lambda i, j, k=k: i == j == k) for k in range(3)]


def Rjk(j, k):
    return mat(3, lambda m, n: f(1, 3) * powers[(j * m - k * n) % 3])


R = [Rjk(k, k) for k in range(3)]
for A, B in product(R, Q):
    require(inner(A, B) == f(1, 3), "inner(A, B) == f(1, 3)")


def check(rho, alpha, tau, expected, axis, measurement):
    require(
        partial(rho) == (alpha, tau) and adj(rho) == rho and (tr(rho) == 1),
        "partial(rho) == (alpha, tau) and adj(rho) == rho and (tr(rho) == 1)",
    )
    marginal = inner(alpha, axis)
    actual = []
    for ray in measurement:
        p = inner(tau, ray)
        numerator = inner(rho, ten(axis, ray))
        require(p > 0 or p == numerator == 0, "p > 0 or p == numerator == 0")
        a = numerator / p - marginal if p else f(0)
        require(abs(a) <= f(1, 10), "abs(a) <= f(1, 10)")
        actual.append((p, a))
    require(actual == expected, "actual == expected")
    return lin(*[(a, ray) for (_, a), ray in zip(actual, measurement)])


# Full-rank example with distinct, nonuniform posteriors.
D = lin((-1, Q[0]), (1, Q[2]))
F = lin((-1, R[0]), (1, R[2]))
x, y, z = f(1, 16), f(1, 32), f(1, 20)
alpha = lin((f(1, 2), I), (x / 2, X), (y / 2, Y), (z / 2, Z))
tau = lin((f(1, 3), J), (f(1, 48), D), (f(1, 48), F))
rho = lin((1, ten(alpha, tau)), (f(1, 120), ten(X, F)), (f(1, 120), ten(Z, D)))
require(
    x * x + y * y + z * z < (1 - 2 * f(2, 5)) ** 2,
    "x * x + y * y + z * z < (1 - 2 * f(2, 5)) ** 2",
)
require(
    f(2, 5) * f(7, 24) - f(1, 60) == f(1, 10) > 0,
    "f(2, 5) * f(7, 24) - f(1, 60) == f(1, 10) > 0",
)
expected = [((1 + f(d, 16)) / 3, d / (20 * (1 + f(d, 16)))) for d in (-1, 0, 1)]
for axis, meas in [(X, R), (Z, Q)]:
    A = check(rho, alpha, tau, expected, axis, meas)
    require(mul(A, tau) != mul(tau, A), "mul(A, tau) != mul(tau, A)")
print("Printed rank 6 verified", expected, flush=True)
# The exceptional plane and its two reflections.
D, F = R[0], Q[0]
Pi = lin((f(3, 2), D), (f(3, 2), F), (-f(3, 2), mul(D, F)), (-f(3, 2), mul(F, D)))
require(
    mul(Pi, Pi) == Pi and tr(Pi) == 2 and (adj(Pi) == Pi),
    "mul(Pi, Pi) == Pi and tr(Pi) == 2 and (adj(Pi) == Pi)",
)
tau = scale(f(1, 2), Pi)
alpha = scale(f(1, 2), I)
U, V = lin((2, D), (-1, J)), lin((2, F), (-1, J))
for A in (U, V):
    require(
        mul(A, A) == J and mul(A, tau) == mul(tau, A),
        "mul(A, A) == J and mul(A, tau) == mul(tau, A)",
    )
rho = lin(
    (f(1, 2), ten(I, tau)),
    (f(1, 20), ten(X, mul(U, tau))),
    (f(1, 20), ten(Z, mul(V, tau))),
)
require(
    mul(ten(I, Pi), rho) == rho and f(1, 4) * (1 - f(2, 10)) == f(1, 5) > 0,
    "mul(ten(I, Pi), rho) == rho and f(1, 4) * (1 - f(2, 10)) == f(1, 5) > 0",
)
expected = [(f(1, 2), f(1, 10)), (f(1, 4), -f(1, 10)), (f(1, 4), -f(1, 10))]
for axis, meas, M in [(X, R, U), (Z, Q, V)]:
    A = check(rho, alpha, tau, expected, axis, meas)
    require(A == scale(f(1, 10), M), "A == scale(f(1, 10), M)")
for A, B in [(U, V), (V, U)]:
    require(
        inner(tau, mul(A, mul(B, mul(B, A)))) == 1,
        "inner(tau, mul(A, mul(B, mul(B, A)))) == 1",
    )
print("Printed rank 4 verified", expected, flush=True)
s = f(1, 10)
c = f(3, 10) * r11
require(c * c + s * s == 1, "c * c + s * s == 1")
P = lin((f(1, 2), I), (s / 2, X), (c * f(1, 2), Z))
N = lin((1, I), (-1, P))
O = lin((c * f(1, 2), X), (-s / 2, Z), (i * f(1, 2), Y))
states = {}
for j, sig in product(range(3), (1, -1)):
    k = (j + 1) % 3
    E = lin(
        (f(1, 2), ten(P, R[j])),
        (f(1, 2), ten(N, R[k])),
        (f(sig, 2), ten(O, Rjk(j, k))),
        (f(sig, 2), ten(adj(O), Rjk(k, j))),
    )
    require(
        E == adj(E) and tr(E) == 1 and (mul(E, E) == E),
        "E == adj(E) and tr(E) == 1 and (mul(E, E) == E)",
    )
    require(
        all(inner(E, H) == 0 for H in states.values()),
        "all((inner(E, H) == 0 for H in states.values()))",
    )
    states[j, sig] = E
for rank in range(1, 7):
    keys = list(states)[:rank]
    weights = {
        k: (f(1) if rank == 1 else (f(3, 4) if k == (0, 1) else f(1, 4 * (rank - 1))))
        for k in keys
    }
    rho = lin(*[(p, states[k]) for k, p in weights.items()])
    require(
        len(weights) == rank
        and sum(weights.values()) == 1
        and (min(weights.values()) > 0),
        "len(weights) == rank and sum(weights.values()) == 1 and (min(weights.values()) > 0)",
    )
    w = [sum((p for (j, e), p in weights.items() if j == m), f(0)) for m in range(3)]
    imbalance = sum(p * e for (j, e), p in weights.items())
    pr = [(w[k] + w[k - 1]) / 2 for k in range(3)]
    tau = lin(*[(p, ray) for p, ray in zip(pr, R)])
    require(max(pr) <= f(1, 2), "max(pr) <= f(1, 2)")
    expR = [
        (p, s * (w[k] - w[k - 1]) / (2 * p) if p else f(0)) for k, p in enumerate(pr)
    ]
    expQ = [(f(1, 3), -s * imbalance * phase) for phase in (1, -f(1, 2), -f(1, 2))]
    require(expR[0][1] > 0 and expQ[0][1] < 0, "expR[0][1] > 0 and expQ[0][1] < 0")
    check(rho, alpha, tau, expR, X, R)
    check(rho, alpha, tau, expQ, Z, Q)
    print("Rank", rank, "at R0 and Q0:", expR[0], expQ[0], flush=True)
require(
    (1 - f(5, 27)) / 4 - 2 * s * s > (s**4 + 2 * s * s) / 10000,
    "(1 - f(5, 27)) / 4 - 2 * s * s > (s ** 4 + 2 * s * s) / 10000",
)
print("All exact rank checks passed", flush=True)

# Pure qutrit input checking that the product order matters in Theorem 2.1.
ray = (1, 2, 3)
tau = mat(3, lambda i, j: f(ray[i] * ray[j], 14))
require(
    mul(tau, tau) == tau and tr(tau) == 1 and (adj(tau) == tau),
    "mul(tau, tau) == tau and tr(tau) == 1 and (adj(tau) == tau)",
)
U = mat(3, lambda i, j: (0, 1, 4)[i] * (i == j))
V = mat(3, lambda i, j: i != j)
require(V == lin((3, R[0]), (-1, J)), "V == lin((3, R[0]), (-1, J))")
a = lin((1, U), (-inner(tau, U), J))
b = lin((1, V), (-inner(tau, V), J))


def ordered(a, b):
    return inner(tau, mul(b, mul(a, mul(a, b))))


require(ordered(a, b) == f(17550, 2401), "ordered(a, b) == f(17550, 2401)")
require(ordered(b, a) == f(34602, 2401), "ordered(b, a) == f(34602, 2401)")
print("The ordered squared norms are", ordered(a, b), "and", ordered(b, a))
