"""A product reference with one or two real factors, in virtual Pauli frames."""

import array
import math
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import pauli as p
import sieve
import integer
from frame import Frame, mu, tau
from pauli import check
from cells import sign


def coordinates(y):
    A, B = p.axes(y.t)
    if not set(A) & y.zero:
        A, B = B, A
    check(len(set(A) & y.zero) == 1 and len(y.zero) in (4, 7), "first real factor")
    real = len(y.zero) == 7
    a, c = sorted(set(A) - y.zero)
    b, d = sorted(set(B) - y.zero)[:2]
    phi = {0: 0, a: 1, b: 2, c: 4, d: 8, a ^ c: 5, b ^ d: 10}
    for i, j in product(A, B):
        phi[i ^ j] = phi[i] ^ phi[j]
    check(
        all(
            p.anti(i, j) == p.anti(phi[i], phi[j]) and phi[i ^ j] == phi[i] ^ phi[j]
            for i, j in product(range(16), repeat=2)
        ),
        "Clifford frame",
    )
    X = sieve.context(y.key)[0]
    Z = {phi[x] for x in y.zero}
    check(Z == {i for i in range(16) if (i & 5) == 5 or (real and (i & 10) == 10)}, "zero axes")
    check(y.positive == sieve.ALL - y.zero, "axes specified")

    def choose(f, d):
        if real:
            C = sorted(phi[a] for a in range(16) if all(a ^ v in y.zero for v in X[f]))
            if d == 4:
                check(not X[f], "free fibre")
                return (0, 5, 10, 15)
        else:
            C = [
                k for k in range(16) if all(p.trans(k ^ phi[v]) or (k ^ phi[v]) == 15 for v in X[f])
            ]
        for W in combinations(C, d):
            if d == 3 and sieve.local(W, 15):
                continue
            if d == 4 and not p.full(W, 15, set()):
                continue
            return W
        raise ValueError(("missing basis", y.key, f, d, C))

    return phi, {f: choose(f, d) for f, d in y.dim.items()}, Z, real


@lru_cache(None)
def word(j):
    """Exponents in X1,X2,Z1,Z2,Y2 and the phase of conjugate raw expectation."""
    check(j & 5 != 5, "first factor has no Y")
    b = int((j & 10) == 10)
    k = j ^ (10 if b else 0)
    return tuple((k >> i) & 1 for i in range(4)) + (b,), b


def coefficient(b, k, a):
    return tau(b) * mu(b, k) * mu(b ^ k, a)


class Angles(Frame):
    def __init__(self, y):
        phi, F, self.z, self.real = coordinates(y)
        self.phi = phi
        super().__init__(y, F, not self.real)
        E = sieve.data(y.key)
        self.ops = {h: [(q, phi[a]) for q, a in W] for h, W in E.items()}
        self.ops[0] = [(z, phi[k]) for k, W in sieve.context(y.key)[3].items() for z, _ in W]
        self.delta = [
            self.virt[i] ^ self.virt[j] ^ (26 if b else 0)
            for (i, j), b in zip(self.labels, self.bits)
        ]

    def operator(self, h, z, k):
        for i, j, f, a, b in self.cells[h]:
            r = a ^ b ^ k
            if r not in self.z:
                u, t = word(r)
                yield i, j, u, t, sign(f & z) * coefficient(b, k, a)
            if not h and k not in self.z and a ^ b not in self.z:
                u, t = word(a ^ b)
                v, w = word(k)
                yield i, j, tuple(x + y for x, y in zip(u, v)), (t - w) % 4, -coefficient(b, 0, a)

    def equations(self):
        for h, ops in self.ops.items():
            if not self.cells[h]:
                continue
            for z, k in ops:
                H = list(self.operator(h, z, k))
                for a, b in self.anchors[h]:
                    T = [Counter(), Counter()]
                    for i, j, u, t, v in H:
                        for label, e, w in self.factors(a, b, i, j):
                            phase = (t + w) % 4
                            T[phase % 2][label, u] += e * v * (1 if phase < 2 else -1)
                    for row in T:
                        if row:
                            yield row

    def reduced(self, cols):
        seen = set()
        for q in self.equations():
            # Absorb the parity monomial of a column, then remove the common
            # Laurent monomial from this equation. Every retained axis is nonzero.
            A = [
                (i, [w - ((self.delta[i] >> j) & 1) for j, w in enumerate(t)], v)
                for (i, t), v in q.items()
                if v and i in cols
            ]
            if not A:
                continue
            mn = [min(x[j] for i, x, v in A) for j in range(5)]
            row = Counter()
            for i, x, z in A:
                v = [u - t for u, t in zip(x, mn)]
                check(all(h % 2 == 0 for h in v), "even exponents")
                for (r, s, t), val in monom(self.real, *(u // 2 for u in v)).items():
                    row[i, r, s, t] += z * val
            R = sorted((i, a, b, e, v) for (i, a, b, e), v in row.items() if v)
            if not R:
                continue
            d = math.gcd(*(x[-1] for x in R)) * (1 if R[0][-1] > 0 else -1)
            x = min(r[1] for r in R)
            y = min(r[2] for r in R)
            z = min(r[3] for r in R)
            rr = tuple((i, a - x, b - y, e - z, v // d) for i, a, b, e, v in R)
            if rr not in seen:
                seen.add(rr)
                yield rr


@lru_cache(None)
def monom(real, a, b, c, d, e):
    """x^a y^b (1-x)^c (1-y-z)^d z^e, with z=0 in the real case."""
    check(not real or not e, "absent Y coordinate")
    out = {}
    for i in range(c + 1):
        for j in range(d + 1):
            for k in range(1 if real else d - j + 1):
                out[a + i, b + j, e + k] = (
                    (-1) ** (i + j + k) * math.comb(c, i) * math.comb(d, j) * math.comb(d - j, k)
                )
    return out


def degree(real, a, b):
    return (
        (x, y, z)
        for x in range(a + 1)
        for y in range(b + 1)
        for z in range(1 if real else b - y + 1)
    )


class Polynomial:
    def __init__(self, m, cols, order):
        self.d = {}
        L = list(m.reduced(cols))
        D = {k: [order, order] for k in sorted(cols)}
        for row in L:
            for i, x, y, z, v in row:
                D[i] = [max(D[i][0], x), max(D[i][1], y + z)]
        col = {}
        for i, (n, k) in D.items():
            for x, y, z in degree(m.real, n, k):
                col[i, x, y, z] = len(col)
        self.n = len(col)
        self.X = array.array("q")
        self.size = 0
        for row in L:
            l = min(D[i][0] - x for i, x, y, z, v in row)
            h = min(D[i][1] - y - z for i, x, y, z, v in row)
            for a, b, c in degree(m.real, l, h):
                Q = sorted((col[i, x + a, y + b, z + c], v) for i, x, y, z, v in row)
                integer.serialize(self.X, Q)
                self.size += 1
        self.tests, self.tags = [], []
        for i in sorted(m.diag & cols):
            n, k = D[i]
            for x, y, z in degree(m.real, n, k):
                for a, b in sorted({(0, 0), (n - x, k - y - z)}):
                    test = {
                        col[i, r, s, t]: v for (r, s, t), v in monom(m.real, x, y, a, b, z).items()
                    }
                    self.tests.append(test)
                    self.tags.append(m.labels[i][0])
        self.tests.append({col[i, 0, 0, 0]: 1 for i in cols & m.diag})


def run(y):
    m = Angles(y)
    live = set(range(len(m.pairs)))
    stages = []
    for order in (0, 1):
        while live:
            live, cols = m.closure(live)
            if not live:
                break
            A = Polynomial(m, cols, order)
            ok, _ = integer.ds(A, A.size, A.X, set(), A.tests, (), 1, 5)
            removed = {i for i, q in zip(A.tags, ok) if q == 1}
            remaining = set() if ok[-1] == 1 else live - removed
            stages.append([len(live), A.n, A.size, ok[-1], len(remaining)])
            if live == remaining:
                break
            live = remaining
    check(not live, ("product case", m.y.key, m.y.t, sorted(y.zero), stages))
    return [sorted(y.zero), stages]
