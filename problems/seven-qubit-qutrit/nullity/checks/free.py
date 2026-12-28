"""Matrix coordinates when the five checks leave one physical qubit untouched."""

import array
import math
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import pauli as p
import sieve
import integer
from frame import Frame, mu, tau
from pauli import check
from cells import J, sign


def embed(a):
    return (a & 1) + 2 * (a & 2)


def imaginary(a):
    return int(a == 3)


def basis(y):
    G, a, b = y.key
    X, S, H, R = sieve.context(y.key)
    s, t, u = sorted(S)
    check(p.anti(s, t), "free site")
    T = [i for i in range(1, 16) if all(not p.anti(j, i) for j in S)]
    check(len(T) == 3, "second qubit")
    phi = {
        x ^ z: embed(j) + 2 * embed(k)
        for j, x in enumerate([0, s, t, u])
        for k, z in enumerate([0, *T])
    }
    check(
        all(
            p.anti(i, j) == p.anti(phi[i], phi[j]) and phi[i ^ j] == phi[i] ^ phi[j]
            for i, j in product(range(16), repeat=2)
        ),
        "virtual map",
    )
    ((q, r),) = [x for x in R[s] if (x[0] | x[1]).bit_count() == 1]
    ((v, w),) = [x for x in R[t] if (x[0] | x[1]).bit_count() == 1]
    bit = q | r
    check(
        (v | w) == bit and bit.bit_count() == 1 and all(not bit & (x | z) for x, z in H),
        "untouched physical site",
    )

    def shift(f):
        return p.parity(f & q) * 4 + p.parity(f & v)

    pos = p.project(a, b)
    B = defaultdict(set)
    ops = []
    for wt, d, z in p.errors(G):
        if not wt or (z | (p.graph(G)[z] ^ d)) & bit:
            continue
        h, l = pos[d]
        k = phi[l + 4 * p.parity(a & z) + 8 * p.parity(b & z)]
        c = (shift(h) ^ k) >> 1
        c = (c & 1) + 2 * (c >> 2)
        if wt == 1:
            check(h != 0 and h not in y.dim, "six-site single")
        if wt == 2:
            B[h].add(c)
        fl = {}
        for f in y.dim:
            l0, l1 = shift(f), shift(f ^ h)
            check(l0 ^ l1 ^ k == embed(c) * 2, "action on the second factor alone")
            fl[f] = sign(z & f) * tau(l1) * mu(l1, k) * mu(l1 ^ k, l0)
        check(h or c, "low check")
        ops.append((wt, h, c, fl))
    check(len(ops) == 18 + 135, "all six-site errors")
    F = {f: sorted(set(J) - B[f]) for f in y.dim}
    return F, ops, phi, bit, shift


def raw(j, k, i):
    """Half the trace of M_v M_j^T M_k M_i for v=j xor k xor i."""
    v = j ^ k ^ i
    return (
        (-1) ** (imaginary(v) + imaginary(j)) * mu(embed(j), embed(k)) * mu(embed(j ^ k), embed(i))
    )


def mask(j):
    return 1 << (j - 1) if j else 0


class Free(Frame):
    def __init__(self, y):
        F, self.ops, self.phi, self.bit, self.shift = basis(y)
        super().__init__(y, F, True)
        self.delta = [
            self.virt[i] ^ self.virt[j] ^ (7 if b else 0)
            for (i, j), b in zip(self.labels, self.bits)
        ]

    def coefficients(self, missing):
        for weight, h, k, fl in self.ops:
            C = self.cells[h]
            if not C:
                continue
            if weight == 1:
                for j0 in J:
                    terms = [
                        (i, j, 0, 0, fl[f] * raw(d, k, c)) for i, j, f, c, d in C if d ^ k ^ c == j0
                    ]
                    yield h, False, terms
            else:
                terms = []
                for i, j, f, c, d in C:
                    v = d ^ k ^ c
                    terms.append(
                        (
                            i,
                            j,
                            mask(v),
                            imaginary(v) + imaginary(k),
                            (-1 if v else 1) * fl[f] * raw(d, k, c),
                        )
                    )
                    if not h:
                        if c ^ d == k:
                            terms.append((i, j, 0, imaginary(k), -raw(d, 0, c)))
                        if c == d:
                            terms.append((i, j, mask(k), 0, 1))
                yield h, False, terms
        C = self.cells[0]
        for x, y in combinations((1, 2, 3), 2):
            terms = []
            for i, j, f, c, d in C:
                if d ^ c == x:
                    terms.append((i, j, mask(y), imaginary(x), raw(d, 0, c)))
                if d ^ c == y:
                    terms.append((i, j, mask(x), imaginary(y), -raw(d, 0, c)))
            yield 0, False, terms
        if missing:
            yield (
                0,
                False,
                [
                    (i, j, 0, imaginary(missing), raw(d, 0, c))
                    for i, j, f, c, d in C
                    if c ^ d == missing
                ],
            )
        for k in (1, 2, 3):
            terms = []
            for i, j, f, c, d in C:
                if d ^ c == k:
                    terms.append((i, j, 0, imaginary(k), raw(d, 0, c)))
                if c == d:
                    terms.append((i, j, mask(k), 0, -2))
            yield 0, True, terms

    def equations(self, missing):
        for h, mass, terms in self.coefficients(missing):
            for a, b in self.anchors[h]:
                Q = [Counter(), Counter()]
                for i, j, v, u, c in terms:
                    if v & mask(missing):
                        continue
                    for r, w, k in self.factors(a, b, i, j):
                        phase = (k + u) % 4
                        Q[phase % 2][r, v] += w * c * (1 if phase < 2 else -1)
                for row in Q:
                    if row:
                        yield mass, row

    def transform(self, missing, cols):
        D = [v & ~mask(missing) for v in self.delta]
        out = set()
        for mass, R in self.equations(missing):
            terms = [(i, v, c) for (i, v), c in R.items() if c and i in cols]
            if not terms:
                continue
            check(len({v ^ D[i] for i, v, c in terms}) == 1, "free site parity")
            mn = [min((v >> j & 1) - (D[i] >> j & 1) for i, v, c in terms) for j in range(3)]
            S = Counter()
            for i, v, c in terms:
                z = tuple(((v >> j & 1) - (D[i] >> j & 1) - mn[j]) // 2 for j in range(3))
                S[i, z] += c
                # (1+T) times the constant part of a mass equation.
                if mass and v == 0:
                    for j in range(3):
                        if j != missing - 1:
                            S[i, tuple(a + int(j == k) for k, a in enumerate(z))] += c
            L = sorted((i, t, v) for (i, t), v in S.items() if v)
            if not L:
                continue
            d = math.gcd(*(v for i, t, v in L)) * (1 if L[0][2] > 0 else -1)
            out.add(tuple((i, t, v // d) for i, t, v in L))
        return sorted(out)


@lru_cache(None)
def monomials(deg, missing):
    return [
        (a, b, c)
        for a in range(deg + 1)
        for b in range(deg - a + 1)
        for c in range(deg - a - b + 1)
        if not missing or not (a, b, c)[missing - 1]
    ]


class Polynomial:
    def __init__(self, m, missing, order, live, cols):
        rows = m.transform(missing, cols)
        deg = {i: order for i in sorted(cols)}
        for row in rows:
            for i, t, c in row:
                deg[i] = max(deg[i], sum(t))
        self.d = {}
        idx = {}
        for i, o in deg.items():
            for t in monomials(o, missing):
                idx[i, t] = len(idx)
        self.n = len(idx)
        self.X = array.array("q")
        self.size = 0
        for row in rows:
            d = min(deg[i] - sum(t) for i, t, c in row)
            for e in monomials(d, missing):
                integer.serialize(
                    self.X,
                    sorted((idx[i, tuple(x + y for x, y in zip(t, e))], c) for i, t, c in row),
                )
                self.size += 1
        self.tags = sorted(live)
        diag = {idx[m.num[t, t, 0][0], (0, 0, 0)]: 1 for t in self.tags}
        self.tests = [{j: 1} for j in diag] + [diag]


def run(y, missing):
    m = Free(y)
    live = set(range(len(m.pairs)))
    stages = []
    for o in (0, 1):
        while live:
            live, cols = m.closure(live)
            if not live:
                break
            A = Polynomial(m, missing, o, live, cols)
            ok, _ = integer.ds(A, A.size, A.X, [], A.tests, (), 1, 5)
            remaining = set() if ok[-1] == 1 else {i for i, v in zip(A.tags, ok) if v != 1}
            stages.append([len(live), A.n, A.size, ok[-1], len(remaining)])
            if live == remaining:
                break
            live = remaining
    check(not live, ("free factor", y.key, missing, stages))
    return [missing, stages]
