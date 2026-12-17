"""Sparse integer polynomial in 17 commuting variables over Z[w]/(w^2 + w + 1), divided by a global positive integer."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations_with_replacement, product
from json import loads
from math import lcm
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


# Each exponent uses four bits in the monomial key. The largest total
# t-degree after both substitutions is 12, so adding keys has no carry.


class Poly:
    def __init__(self, terms, d=1):
        self.terms = {k: v for k, v in terms.items() if v != (0, 0)}
        self.d = d

    def __add__(self, o):
        if isinstance(o, int):
            if o == 0:
                return self
            o = constant(o)
        nd = lcm(self.d, o.d)
        sa, sb = nd // self.d, nd // o.d
        t = {k: (a * sa, b * sa) for k, (a, b) in self.terms.items()}
        for k, (c, d) in o.terms.items():
            a, b = t.get(k, (0, 0))
            t[k] = (a + sb * c, b + sb * d)
        return Poly(t, nd)

    __radd__ = __add__

    def __mul__(self, o):
        if isinstance(o, int):
            o = constant(o)
        t = {}
        for k, (a, b) in self.terms.items():
            for j, (c, d) in o.terms.items():
                e, f = t.get(j + k, (0, 0))
                t[j + k] = (e + a * c - b * d, f + a * d + b * c - b * d)
        return Poly(t, self.d * o.d)

    __rmul__ = __mul__

    def __truediv__(self, o):
        require(type(o) is int and o > 0, "type(o) is int and o > 0")
        return Poly(self.terms, self.d * o)

    def __neg__(self):
        return self * (-1)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return o + (-self)

    def __len__(self):
        return len(self.terms)

    def real(self):
        return all(b == 0 for a, b in self.terms.values())

    def at(self, var, power):
        unit = 1 << (var * 4)
        return Poly(
            {
                k - unit * power: v
                for k, v in self.terms.items()
                if (k // unit) % 16 == power
            },
            self.d,
        )


def constant(a, b=0):
    return Poly({0: (a, b)})


def variable(i):
    return Poly({1 << (4 * i): (1, 0)})


w = constant(0, 1)
one = constant(1)
zero = constant(0)


class Mat:
    def __init__(self, entry):
        self.mat = [[entry(i, j) for j in range(3)] for i in range(3)]

    def __add__(self, other):
        if type(other) is int and other == 0:
            return self
        return Mat(lambda i, j: self.mat[i][j] + other.mat[i][j])

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, Mat):
            return Mat(
                lambda i, j: sum(self.mat[i][k] * other.mat[k][j] for k in range(3))
            )
        return Mat(lambda i, j: self.mat[i][j] * other)

    def __sub__(self, other):
        return self + other * (-1)

    def __truediv__(self, n):
        return Mat(lambda i, j: self.mat[i][j] / n)

    def tr(self):
        return sum(self.mat[i][i] for i in range(3)) / 3

    def jordan(self, other):
        return (self * other + other * self) / 2


def power(matrix, n):
    result = I
    for _ in range(n):
        result = result * matrix
    return result


I = Mat(lambda i, j: constant(int(i == j)))
S = Mat(lambda i, j: constant(int(i == (j + 1) % 3)))
D = Mat(lambda i, j: [one, w, w * w][i] if i == j else zero)
W = [
    power(S, a) * power(D, b) * ([one, w, w * w][(2 * a * b) % 3])
    for a in range(3)
    for b in range(3)
]
t = [variable(i) for i in range(9)]
x, ac, ap, am, z, bc, bp, bm = [variable(i) for i in range(9, 17)]
T = sum(A * ti for A, ti in zip(W, t))
TT = T * T
P = TT.tr()


def mean(H):
    return (TT * H).tr()


def gamma(H, K):
    return (mean(H.jordan(K)) + 2 * (T * H * T * K).tr()) / 3


def skew(H):
    return mean(H * H) - (T * H * T * H).tr()


A0 = D * ap + (D * D) * am
B0 = S * bp + (S * S) * bm
A = A0 + I * ac
B = B0 + I * bc
U = A + I * x
V = B + I * z
J = U.jordan(V) - I * (x * z)


def F(H, K, H0):
    return (
        2 * gamma(K, H.jordan(J)) / 5
        - 2 * x * z * mean(J) / 5
        + 2 * x * z * gamma(K, H0) / 3
    )


def lhs():
    sym = (F(U, V, A) + F(V, U, B)) / 2
    L = z * z * mean(A * A) + x * x * mean(B * B)
    skew1 = z * z * skew(A) + x * x * skew(B)
    skew2 = (A * A).tr() * skew(B) + (B * B).tr() * skew(A)
    return P * (
        sym - 483 * mean(J * J) / 2500 + 5 * skew1 + 225 * skew2 / 1000 - 13 * L / 1000
    )


def read_data():
    grams = loads(Path(__file__).with_name("grams.json").read_text())
    require(len(grams) == 3, "len(grams) == 3")
    for h, (denom, *rows) in zip((0, 1, 4), grams):
        require(type(denom) is int and denom > 0, "type(denom) is int and denom > 0")
        require(
            [len(row) for row in rows] == list(range(75, 0, -1)),
            "[len(row) for row in rows] == list(range(75, 0, -1))",
        )
        require(
            all(type(x) is int for row in rows for x in row),
            "all((type(x) is int for row in rows for x in row))",
        )
        yield (
            h,
            denom,
            [[rows[min(i, j)][abs(j - i)] for j in range(75)] for i in range(75)],
        )


def characteristic(A):
    # Faddeev-LeVerrier recurrence, symmetric commuting factors. Check
    # the final product is zero on *all* entries when stopping early.
    n = len(A)
    B = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        C = [[0] * n for _ in range(n)]
        for i, row in enumerate(A):
            for j in range(i + 1):
                C[i][j] = C[j][i] = sum(a * b for a, b in zip(row, B[j]))
        coefficient, rem = divmod(-sum(C[i][i] for i in range(n)), k)
        require(rem == 0, "rem == 0")
        if coefficient == 0:
            require(not any(any(row) for row in C), "not any((any(row) for row in C))")
            require(
                all(
                    sum((a * b for a, b in zip(row, col))) == 0
                    for row in A
                    for col in B
                ),
                "all((sum((a * b for a, b in zip(row, col))) == 0 for row in A for col in B))",
            )
            return k - 1, n - k + 1
        require((-1) ** k * coefficient > 0, "(-1) ** k * coefficient > 0")
        for i in range(n):
            C[i][i] += coefficient
        B = C
    return n, 0


def label(i):
    return divmod(i, 3)


def add(*ij):
    return 3 * (sum(label(i)[0] for i in ij) % 3) + sum(label(i)[1] for i in ij) % 3


def basis(h):
    seq = (
        [(p, 0) for p in range(1, 4)]
        + [(0, q) for q in range(1, 4)]
        + [(p, q) for q in range(1, 4) for p in range(1, 4)]
    )
    col = [
        (i, j, p, q)
        for i, j in combinations_with_replacement(range(9), 2)
        for p, q in seq
        if add(i, j, [0, 0, 1, 2][p], [0, 0, 3, 6][q]) == h
    ]
    require(len(col) == 75, "len(col) == 75")
    return col


def act(i, j, p, q, sign_a, sign_b, swap):
    def t_permute(idx):
        a, b = label(idx)
        a, b = sign_a * a % 3, sign_b * b % 3
        if swap:
            a, b = b, a
        return 3 * a + b

    def freq_permute(freq, sign):
        return freq if sign == 1 or freq < 2 else 5 - freq

    i, j = t_permute(i), t_permute(j)
    p, q = freq_permute(p, sign_b), freq_permute(q, sign_a)
    if swap:
        p, q = q, p
    return sum(1 << (4 * d) for d in (i, j, 9 + p, 13 + q))


def rhs():
    grams = list(read_data())
    scale = 8 * lcm(*(g[1] for g in grams))
    coeff = defaultdict(int)
    for h, d, M in grams:
        col = basis(h)
        pref = (1 if h == 0 else 4) * (scale // (8 * d))
        for s, t, swap in product((1, -1), (1, -1), (True, False)):
            left = [act(*term, -s, -t, swap) for term in col]
            right = [act(*term, s, t, swap) for term in col]
            for mi, row in zip(left, M):
                for mj, weight in zip(right, row):
                    coeff[mi + mj] += weight * pref
    print("gram support including zero positions", len(coeff))
    return Poly({k: (v, 0) for k, v in coeff.items()}, scale)


def check_bounds(f, degree):
    for k in f.terms:
        exps = [k >> (4 * i) & 15 for i in range(17)]
        require(
            sum(exps[:9]) == degree and sum(exps[9:13]) == 2 and (sum(exps[13:]) == 2),
            "sum(exps[:9]) == degree and sum(exps[9:13]) == 2 and (sum(exps[13:]) == 2)",
        )


def substitute(f, var, num):
    # S^2 f(..., num/S, ...). Here S = tr T^2 and the true states satisfy S = 1.
    return P * (P * f.at(var, 0) + num * f.at(var, 1)) + num * num * f.at(var, 2)


def verify_identity():
    l = lhs()
    r = rhs()
    require(l.real() and r.real(), "l.real() and r.real()")
    f = l - r
    print(
        "lhs, rhs, union, nonzero difference",
        len(l),
        len(r),
        len(l.terms.keys() | r.terms.keys()),
        len(f),
    )
    check_bounds(l, 4)
    check_bounds(r, 4)
    g = substitute(f, 10, -mean(A0))
    print("terms after first substitution", len(g))
    check_bounds(g, 8)
    residual = substitute(g, 14, -mean(B0))
    print("terms after both substitutions", len(residual))
    check_bounds(residual, 12)
    require(not residual.terms, "not residual.terms")


def verify_charpoly():
    for h, _, g in read_data():
        rank, nullity = characteristic(g)
        require((rank, nullity) == (64, 11), "unexpected characteristic polynomial")
        print(
            "Label",
            h,
            "alternating signs through degree",
            rank,
            "nullity",
            nullity,
            flush=True,
        )


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument(
        "--spectrum",
        action="store_true",
        help="also compute the three characteristic polynomials",
    )
    options = args.parse_args()
    verify_identity()
    if options.spectrum:
        verify_charpoly()
