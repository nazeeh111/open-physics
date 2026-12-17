#!/usr/bin/env python3
"""Integer and rational checks for the binary support.

The auxiliary table of matrices is untrusted. We correct the coefficients
over Q, then test all polynomial identities and positive definiteness.
Only the Python standard library is needed. See the accompanying paper.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement as cwr
from math import comb, gcd, lcm
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Polynomials in the eight state variables followed by the six readout
# variables. Each monomial is a sorted tuple of variable indices.
def add(*rows):
    y = defaultdict(int)
    for r in rows:
        for k, v in r.items():
            y[k] += v
    return {k: v for k, v in y.items() if v}


def prod(*rows):
    h = {(): 1}
    for r in rows:
        y = defaultdict(int)
        for a, b in h.items():
            for i, j in r.items():
                y[tuple(sorted(a + i))] += b * j
        h = y
    return {k: v for k, v in h.items() if v}


def mul(x, q):
    return {k: v * q for k, v in x.items() if v * q}


def sq(x):
    return prod(x, x)


def op(x, y):
    return add(x, mul(y, -1))


s = [0, 1, 1, 0] * 2 + [0, 0, 1, 1, 0, 1]
im = [0, 0, 0, 1] * 2 + [0, 0, 0, 0, 1, 1]


def par(k):
    return sum(s[i] for i in k) % 2 + 2 * (sum(im[i] for i in k) % 2)


a, b, c, y, u, w, g, t, A, B, C, D, E, F0 = [{(i,): 1} for i in range(14)]


def basis():
    rows = []
    for S, T in [(B, D), (E, F0)]:
        rows.extend(
            [
                add(prod(sq(a), S), prod(a, b, T)),
                add(prod(a, b, S), prod(sq(a), T)),
                prod(op(sq(b), sq(a)), S),
                prod(op(sq(b), sq(a)), T),
            ]
        )
    for i, j in cwr(range(8), 2):
        if i == 0 and j == 4 or j < 2:
            continue
        rows.extend([{(i, j, 8 + k): 1} for k in range(6) if k != 0 or j >= 4])
    return [[r for r in rows if par(next(iter(r))) == m] for m in range(4)]


@lru_cache(None)
def norm(k):
    if 0 in k and 4 in k:
        l = list(k)
        l.remove(0)
        l.remove(4)
        return add(
            *(
                mul(norm(tuple(sorted(l + [i, i + 4]))), -1 if i == 1 else -2)
                for i in [1, 2, 3]
            )
        )
    if 9 in k and 13 in k:
        require(k[-2:] == (9, 13), "angular degree")
        return {k[:-2] + (11, 12): 1}
    if 8 in k and 10 in k:
        require(k[-2:] == (8, 10), "angular degree")
        return {k[:-2] + (9, 11): -1, k[:-2] + (12, 13): -1}
    return {k: 1}


def reduce_poly(p):
    return add(*(mul(norm(k), v) for k, v in p.items()))


# Bivariate polynomials with integer coefficients. The unit monomial
# has index (0,0). All denominators have already been cleared.
class Poly(dict):
    def __add__(self, b):
        if isinstance(b, int):
            b = {(0, 0): b}
        q = Poly(self)
        for k, v in b.items():
            d = q.get(k, 0) + v
            if d:
                q[k] = d
            else:
                q.pop(k, None)
        return q

    __radd__ = __add__

    def __mul__(self, b):
        if isinstance(b, int):
            return Poly({k: v * b for k, v in self.items() if v * b})
        y = defaultdict(int)
        for (a, d), v in self.items():
            for (i, j), w in b.items():
                y[a + i, d + j] += v * w
        return Poly({k: v for k, v in y.items() if v})

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, "exponent")
        r = Poly({(0, 0): 1})
        for _ in range(n):
            r = r * self
        return r


def coefficients(ep, weak):
    """Return the core, two penalties and centering term, scaled by 40.
    h = t^2, L = 1 + h, W = 1 + b0^2, d = L W, e = L W^2.
    The scaled angular pair uses P -> e P and N -> e N.
    The series value is 1/15 + ep/10. No division by a coordinate.
    """
    t, b0 = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    h = t * t
    L = 1 + h
    W = 1 + b0 * b0
    d = L * W
    e = d * W
    J = t * (1 - b0 * b0)
    K = 2 * t * b0
    vx = d * d - 4 * K * K
    vz = d * d - 4 * J * J
    # x=2K/d, z=2J/d. Series enters via 30S=2+3ep.
    s = 2 + 3 * ep
    # 10 f_1 and 10 f_2
    f = 10 + h * s
    r = 10 + (3 + h) * s
    # Kernel entries, all scaled by 30 L W^4
    D0 = 30 * L * W**4
    D1 = 60 * J * W**3
    M0 = (D0, 60 * K * W**3, D0 - 60 * J**2 * W**2)
    M1 = (D1, 2 * K * J * (25 + h * s) * W**2, 4 * J * K**2 * f * W)
    M2 = (
        D0 - 60 * K**2 * W**2,
        4 * K * J**2 * f * W,
        -30 * (1 - h) * W**4 + 2 * r * J**2 * K**2,
    )
    a, b, c, y, u, w, g, j0, A, B, C, D, R, F0 = [{(i,): 1} for i in range(14)]
    aY = 30 * (1 - h) * W**4
    cY = -aY + 2 * (1 - h) * W**2 * f * K**2
    gg = 15 - 10 * h - h * h * s
    A0 = mul(A, W * W)
    E = mul(C, vx)

    def ang(P, N, Y):
        return add(sq(P), mul(add(sq(N), sq(Y)), vx * W * W))

    def branch(H, R, P, N, Y, sign=1):
        M = op(P, mul(N, 2 * K * W))
        N0 = mul(N, e)
        mid = prod(M, N0)
        m2, n2 = sq(M), sq(N0)

        def form(matrix, yy):
            i, j, k = matrix
            return add(
                mul(m2, i), mul(mid, 2 * j), mul(n2, k), mul(sq(Y), yy * vx * W * W)
            )

        den = add(mul(add(sq(H), sq(R)), D0), mul(prod(H, R), 2 * D1))
        val = add(
            prod(sq(H), form(M0, aY)),
            mul(prod(H, R, form(M1, 0)), 2),
            prod(sq(R), form(M2, cY)),
        )
        return op(prod(den, ang(P, N, Y)), mul(val, sign))

    gap = add(
        branch(add(a, b), add(u, w), add(A0, E), add(B, D), add(R, F0)),
        branch(op(a, b), op(u, w), op(A0, E), op(B, D), op(R, F0)),
        mul(branch(c, g, A0, B, R), 4),
        mul(branch(y, j0, A0, B, R), 4),
        mul(branch(c, g, E, D, F0, -1), 4),
        mul(branch(y, j0, E, D, F0, -1), 4),
    )
    U = add(sq(a), sq(b), mul(add(sq(c), sq(y)), 2))
    V = add(sq(u), sq(w), mul(add(sq(g), sq(j0)), 2))
    total = add(U, V)
    core = mul(prod(total, gap), 12 * L**3 * W**4)
    imag = prod(total, op(prod(A0, F0), prod(E, R)), op(prod(c, j0), prod(y, g)))
    core = add(core, mul(imag, 384 * K * gg * (d * d - 2 * K * K) * L**2 * W**7))
    marginal = mul(
        add(
            mul(add(prod(a, b), prod(u, w)), d), mul(add(prod(a, w), prod(b, u)), 2 * J)
        ),
        2,
    )
    center = add(
        prod(total, add(prod(A0, B), prod(E, D), mul(add(sq(B), sq(D)), -2 * K * W))),
    )
    center = add(
        mul(center, d),
        prod(marginal, add(prod(A0, D), prod(B, E), mul(prod(B, D), -4 * K * W))),
    )
    adjust = mul(prod(V, center), -2880 * K * L**3 * W**8)
    # On the optional weaker estimate use lambda = 23/32 - (9/40) z^2
    Y = add(ang(A0, B, R), ang(E, D, F0))
    p = op(prod(a, add(mul(w, 2), g)), prod(u, add(mul(b, 2), c)))
    q = op(prod(b, g), prod(c, w))
    py = op(prod(a, j0), prod(u, y))
    qy = op(prod(op(mul(c, 4), b), j0), prod(y, op(mul(g, 4), w)))
    xy = op(prod(add(mul(b, 2), c), j0), prod(add(mul(w, 2), g), y))
    p2 = add(sq(p), mul(sq(py), 9), mul(sq(xy), 2))
    q2 = add(mul(sq(q), 9), sq(qy), mul(sq(xy), 2))
    common = mul(Y, ((115 * d * d - 144 * J * J) if weak else 160 * d * d) * vz * W**4)
    return [
        reduce_poly(row) for row in (core, prod(p2, common), prod(q2, common), adjust)
    ]


def tensor(weak=False):
    """Power coefficients indexed by (field, t exponent, b0 exponent)."""
    data = coefficients(0, weak)
    data.append(op(coefficients(1, weak)[0], data[0]))
    result = []
    for field in data:
        v = defaultdict(dict)
        for monomial, row in field.items():
            for (i, j), c in row.items():
                require(
                    i <= 17 and j <= 24 and isinstance(c, int),
                    "incorrect polynomial degrees",
                )
                if c:
                    v[i, j][monomial] = c
        result.append(v)
    return result


def integer(row):
    q = lcm(*(v.denominator for v in row.values()))
    t = [int(q * v) for v in row.values()]
    g = gcd(*t)
    return {i: z // g for i, z in zip(row, t)}


def axpy(a, c, b):
    if not c:
        return a
    out = a.copy()
    for i, z in b.items():
        w = out.get(i, 0) + c * z
        if w:
            out[i] = w
        elif i in out:
            del out[i]
    return out


def elementary(g):
    bases = {}
    for y in g:
        row = y
        for i, u in bases.items():
            if i in row:
                row = axpy(row, -row[i], u)
        if row:
            k = min(row)
            row = {i: F(y, row[k]) for i, y in row.items()}
            for i, u in bases.items():
                if k in u:
                    bases[i] = axpy(u, -u[k], row)
            bases[k] = row
    return [integer(bases[k]) for k in sorted(bases)]


def groups(rows):
    out = [[] for _ in range(4)]
    for polynomial in rows:
        if polynomial:
            signs = {par(k) for k in polynomial}
            require(len(signs) == 1, "inhomogeneous parity")
            out[signs.pop()].append(polynomial)
    return [elementary(block) for block in out]


def transversal():
    return [
        prod(x, s)
        for l, r in [
            ([a, b, c, y], [add(mul(w, 2), g), t]),
            ([u, w, g, t], [add(mul(b, 2), c), y]),
        ]
        for x in l
        for s in r
    ]


def active():
    rows = []
    for Y, Z in [(B, D), (E, F0)]:
        parts = [
            prod(c, C),
            prod(c, Z),
            prod(y, C),
            prod(y, Z),
            prod(g, Y),
            prod(g, C),
            prod(t, Y),
            prod(t, C),
            add(prod(u, Y), prod(w, Z)),
            add(prod(u, Z), prod(w, Y)),
        ]
        for row in parts:
            rows.extend(reduce_poly(prod(row, k)) for k in (a, b, c, y, u, w, g, t))
    for row in transversal():
        rows.extend(reduce_poly(prod(row, field)) for field in (A, B, C, D, E, F0))
    return groups(rows)


def edge():
    rows = [reduce_poly(prod(row, field)) for row in transversal() for field in (A, C)]
    for r in (c, y, g, t):
        for k in (a, b, c, y, u, w, g, t):
            rows.append(reduce_poly(prod(C, k, r)))
    swap = {9: 11, 11: 9, 12: 13, 13: 12}
    for block in basis():
        for row in block:
            if any(k[-1] in swap for k in row):
                if any(k[:2] == (4, 5) for k in row):
                    continue
                for k, wt in list(row.items()):
                    if k[:2] in ((4, 4), (5, 5)):
                        row = add(row, {(4, 5, swap[k[-1]]): wt})
                rows.append(row)
    return groups(rows)


def joint(start):
    G = basis()
    W = edge()
    R = active()
    # Codes 0,1,3,4 represent 1, y, u, uy on the first box.
    # Sums encode distinct ordered monomials in the auxiliary variables.
    if start:
        return [
            [(k, x) for k, R0 in [(0, v), (1, v), (3, z), (4, g)] for x in R0]
            for v, z, g in zip(R, W, G)
        ]
    return [[(0, x) for x in z] + [(1, x) for x in g] for z, g in zip(W, G)]


@lru_cache(None)
def schema(start):
    rows = joint(start)
    idx = []
    rhs = []
    for s, r in enumerate(rows):
        for i, j in cwr(range(len(r)), 2):
            m, p = r[i]
            n, q = r[j]
            eq = mul(reduce_poly(prod(p, q)), 1 if i == j else 2)
            rhs.append({(m + n,) + k: v for k, v in eq.items()})
            idx.append((s, i, j))
    piv = {}
    # Reduce columns to normalized leading terms in coefficient space.
    for j, row in sorted(
        enumerate(rhs), key=lambda v: (len(v[1]), max(map(abs, v[1].values())), v[0])
    ):
        z = {j: 1}
        while row:
            i = min(row)
            if i not in piv:
                a = F(1, row[i])
                piv[i] = mul(row, a), mul(z, a)
                break
            y, h = piv[i]
            z = axpy(z, -row[i], h)
            row = axpy(row, -row[i], y)
    ops = []
    for i in sorted(piv, reverse=True):
        a, h = piv[i]
        for k, z in a.items():
            if k == i:
                continue
            if k in piv:
                h = axpy(h, -z, piv[k][1])
        piv[i] = (a, h)
    for i, (_, h) in piv.items():
        q = lcm(*(z.denominator for z in h.values()))
        ops.append((i, q, [(k, int(z * q)) for k, z in h.items()]))
    return idx, rhs, ops, [len(r) for r in rows], lcm(*(q for i, q, h in ops))


ACCEL = None


def checkpositive(a, scale, err=None, bits=46):
    """The integer rounding errors at one step have magnitude < 2.
    A diagonal correction of twice the remaining order suffices.
    """
    from math import isqrt

    require(scale > 0, "invalid denominator")
    n = len(a)
    size = 1 << bits
    b = [
        [z * size // scale - (n if i == j else 0) for j, z in enumerate(row[: i + 1])]
        for i, row in enumerate(a)
    ]
    if ACCEL is not None:
        import ctypes

        nums = [z for row in b for z in row]
        require(
            1 <= n <= 256 and min(nums) >= -(1 << 63) and max(nums) < 1 << 63,
            "accelerator range",
        )
        arr = (ctypes.c_int64 * (n * n))(
            *(v for row in b for v in row + [0] * (n - len(row)))
        )
        r = ACCEL(n, arr)
        require(r >= 0, "range in Schur test")
        return r == 1

    def trunc(x, d):
        return x // d if x >= 0 else -((-x) // d)

    for m in range(n - 1, -1, -1):
        row = b.pop()
        if row[m] <= 0:
            if err is not None:
                err.append((m, row[m]))
            return False
        d = isqrt(row[m] << 64)
        w = [trunc(x << 64, d) for x in row[:m]]
        require(all(abs(z) <= 1 << 62 for z in w), "range in Schur test")
        for i, v in enumerate(b):
            for j in range(i + 1):
                v[j] -= trunc(w[i] * w[j], 1 << 64)
            v[i] -= 2 * m
    return True


def corrected(start, Q, scale0, y, codes, bits=46):
    idx, rhs, ops, lens, ml = schema(start)
    """Fit the data to the exact target and verify the four blocks.
    The last residual is recomputed from the original polynomials.
    """
    den = lcm(Q, scale0)
    r = {k: z * (den // scale0) for k, z in y.items()}
    candidates = [i * (den // Q) for i in codes]

    def resid(x, t):
        for z, g in zip(x, rhs):
            for k, v in g.items():
                t[k] = t.get(k, 0) - v * z

    resid(candidates, r)
    final = [z * ml for z in candidates]
    changes = [0] * len(candidates)
    for k, q, t in ops:
        v = r.get(k, 0) * (ml // q)
        for i, p in t:
            changes[i] += v * p
    D = den * ml
    final = [x + y for x, y in zip(final, changes)]
    t = {k: z * (D // scale0) for k, z in y.items()}
    resid(final, t)
    if any(t.values()):
        raise ArithmeticError("bad target")
    blocks = [[[0] * n for _ in range(n)] for n in lens]
    for v, (s, i, j) in zip(final, idx):
        blocks[s][i][j] = blocks[s][j][i] = v
    err = []
    for a in blocks:
        if not checkpositive(a, D, err, bits):
            raise ArithmeticError("indefinite", err)


# Intervals, blend, centering, two tangent scales, angle bound
# (in thousandths), and upper increment of S (in ten-thousandths).
ZONES = [
    (0, 100, 250, 500, 160, 200, 520, 100),
    (100, 200, 200, 255, 0, 170, 520, 120),
    (200, 290, 160, 180, 0, 170, 510, 150),
    (290, 460, 100, 100, 0, 180, 500, 250),
    (460, 730, 70, 30, 0, 160, 470, 600),
    (730, 900, 110, 0, 0, 150, 400, 840),
]


def geometry():
    endpoint = 0
    for a, b, eta, beta, m, n, w, high in ZONES:
        require(a == endpoint and a < b and w > 0, "intervals")
        require(
            0 <= eta <= 1000 and n > 0 and (m > 0 if not a else m == 0),
            "blend or tangent",
        )
        r = F(2000 * a, 1000000 + a * a)
        bound = F(1000000 - w * w, 1000000 + w * w) ** 2
        require(
            sum(
                r ** (2 * k) * (F(1, 2 * k + 3) - bound / (2 * k + 1))
                for k in range(15)
            )
            > 0,
            "angular range",
        )
        endpoint = b
    require(endpoint == 900, "cap")


def controls(n, a, b, base, scale):
    """Bernstein coefficients of powers after an optional tangent step.
    For the step, slot 0 is the constant and slot 1 the linear
    coefficient times scale/1000. Slot 2 contains the remaining test.
    """
    c = lcm(*(comb(n, j) for j in range(n + 1)))
    den = c * base**n * 10**6
    output = []
    for i in range(n + 1):
        v = [
            sum(
                comb(j, k)
                * comb(i, k)
                * (c // comb(n, k))
                * a ** (j - k)
                * (b - a) ** k
                for k in range(min(i, j) + 1)
            )
            * base ** (n - j)
            for j in range(n + 1)
        ]

        def test(j, v=v):
            main = (
                2 if scale else 0,
                10**6 * v[j] + (scale**2 * v[j - 2] if j >= 2 else 0),
            )
            if not scale or j >= 2:
                return [main]
            return [(j, den if j == 0 else (den // 1000) * scale), main]

        output.append([[p for p in test(j) if p[1]] for j in range(n + 1)])
    return den, output


def targets(raw, zone):
    a, b, eta, beta, first, second, angle, high = zone
    require(high * 1000 >= b * b, "series enclosure")
    dt, ct = controls(17, a, b, 1000, first)
    dw, cw = controls(24, 0, angle, 1000, second)
    den = 40000 * dt * dw
    src = []
    main, q0, q1, c, extra = raw
    for i in range(18):
        for j in range(25):
            k = (i, j)
            row = add(
                *(
                    mul(p.get(k, {}), w)
                    for p, w in zip([main, q0, q1, c], [1000, 1000 - eta, eta, beta])
                )
            )
            src.append((i, j, row, mul(extra.get(k, {}), high)))
    for i, coeff in enumerate(ct):
        base = defaultdict(int)
        delta = defaultdict(int)
        for a0, b0, r, d in src:
            for u, w in coeff[a0]:
                for part, y in [(r, base), (d, delta)]:
                    for mon, c0 in part.items():
                        y[3 * u, b0, mon] += w * c0
        for j, angular in enumerate(cw):
            cases = []
            for part in (base, delta):
                y = defaultdict(int)
                for (u, b0, mon), c0 in part.items():
                    for v, w in angular[b0]:
                        y[(u + v,) + mon] += w * c0
                cases.append(y)
            yield i, j, 0, den, cases[0]
            yield i, j, 1, den, add(*cases)


def read_row(f, n):
    v = f.readline().split()
    require(len(v) == n, "record length")
    return list(map(int, v))


def reconstruct(factors, rows):
    """Exact row times matrix. The signed dot products are packed
    as digits in a power of two, with a half-radix offset. The radix
    dominates twice the largest possible absolute dot product.
    """
    width = len(factors[0])
    r = max(abs(z) for v in factors for z in v)
    s = max(1, max(sum(map(abs, u)) for u in rows))
    nbytes = max(1, ((2 * r * s).bit_length() + 7) // 8)
    half = 1 << (8 * nbytes - 1)
    require(half > r * s, "packing")
    ones = int.from_bytes((1).to_bytes(nbytes, "little") * width, "little")
    vec = [
        int.from_bytes(
            b"".join((z + r).to_bytes(nbytes, "little") for z in v), "little"
        )
        - r * ones
        for v in factors
    ]
    for u in rows:
        val = half * ones + sum(x * t for x, t in zip(u, vec))
        b = val.to_bytes(width * nbytes, "little")
        yield [
            int.from_bytes(b[i : i + nbytes], "little") - half
            for i in range(0, len(b), nbytes)
        ]


def locations(start):
    idx, _, ops, _, _ = schema(start)
    pivot = {j for _, _, t in ops for j, p in t}
    rows = joint(start)
    pieces = [[] for _ in range(9 if start else 3)]
    for k, (s, i, j) in enumerate(idx):
        if k not in pivot:
            pieces[rows[s][i][0] + rows[s][j][0]].append(k)
    return pieces


def records(f, d):
    start = d == 0
    box, scale = read_row(f, 2)
    require(box == d and scale > 0, "sector header")
    slots = locations(start)
    streams = []
    for cols in slots:
        (rank,) = read_row(f, 1)
        require(1 <= rank <= 900, "rank")
        factors = [read_row(f, len(cols)) for _ in range(rank)]
        rows = [read_row(f, rank) for _ in range(900)]
        streams.append(reconstruct(factors, rows))
    require(not f.read().strip(), "trailing data")
    for _ in range(900):
        current = [0] * len(schema(start)[0])
        for cols, S in zip(slots, streams):
            for col, val in zip(cols, next(S)):
                current[col] = val
        yield scale, current


def verify_sector(d, raw):
    zone = ZONES[d]
    path = Path(__file__).with_name("plane" + str(d) + ".txt")
    total = 0
    with path.open("r", encoding="ascii") as f:
        vectors = records(f, d)
        for i, j, end, den, co in targets(raw, zone):
            scale, code = next(vectors)
            try:
                corrected(d == 0, scale, den, co, code, 44 if d == 5 else 46)
            except ArithmeticError as e:
                raise ArithmeticError("invalid Gram certificate", d, i, j, end) from e
            total += 1
            if j == 24 and end:
                print("Verified sector", d, "radial control", i, flush=True)
    require(total == 900, "coverage")
    return total


def main():
    import argparse

    global ACCEL
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sector", type=int, choices=range(len(ZONES)))
    p.add_argument(
        "--accelerator", type=Path, help="path to a trusted local build of schur.c"
    )
    args = p.parse_args()
    if args.accelerator is not None:
        import ctypes

        ACCEL = ctypes.CDLL(str(args.accelerator.resolve())).positive
        ACCEL.argtypes = (ctypes.c_int, ctypes.POINTER(ctypes.c_int64))
        ACCEL.restype = ctypes.c_int
    geometry()
    sections = range(len(ZONES)) if args.sector is None else [args.sector]
    data = {}
    total = 0
    for i in sections:
        weak = i == 1
        if weak not in data:
            data[weak] = tensor(weak)
        total += verify_sector(i, data[weak])
    if args.sector is None:
        require(total == 5400, "coverage")
    print("Verified", total, "identities and", 4 * total, "positive matrices")


if __name__ == "__main__":
    main()
