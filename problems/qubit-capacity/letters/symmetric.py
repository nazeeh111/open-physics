"""Exact resampling Gram matrices in a transposition-odd sector."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, lcm

TARGET = Fraction(10127, 15000)


def posdef(matrix):
    m = [row.copy() for row in matrix]
    pivots = []
    den = 1
    for i in range(len(m)):
        a = m[i][i]
        pivots.append(a)
        if a <= 0:
            return i, a, pivots
        for j in range(i + 1, len(m)):
            for k in range(j, len(m)):
                v = a * m[j][k] - m[j][i] * m[i][k]
                assert v % den == 0
                m[j][k] = m[k][j] = v // den
        den = a
    return len(m), den, pivots


def odd_gram(n, charge, t=TARGET):
    unit = 2 * t.denominator
    mult = 2 * t.numerator
    r, p = (unit + mult) // 2, (unit - mult) // 2
    full = (1 << n) - 1

    def one(a, b, bit):
        if (a ^ b) & bit:
            return [(a, b, mult)]
        return [(a, b, r), (a ^ bit, b ^ bit, p)]

    @cache
    def elem(b, c, k, l, mask):
        if mask == 0:
            return int(b.bit_count() == k and c.bit_count() == l)
        bit = mask & -mask
        return sum(v * elem(x, y, k, l, mask ^ bit) for x, y, v in one(b, c, bit))

    def entry(i, j):
        a, b, k = i
        c, d, l = j
        cost = unit * elem(b, d, k, l, full) if a == c else 0
        cond = 0
        for m in range(n):
            bit = 1 << m
            for x, y, u in one(a, b, bit):
                for z, w, v in one(c, d, bit):
                    if x == z:
                        cond += u * v * elem(y, w, k, l, full ^ bit)
        return cost, cond

    def swap(x):
        return x ^ 3 if x & 3 in (1, 2) else x

    basis = []
    for a, b, k in product(range(full + 1), range(full + 1), range(n + 1)):
        if charge != a.bit_count() - b.bit_count() + k:
            continue
        x, y = swap(a), swap(b)
        if (a, b) < (x, y):
            basis.append(((a, b, k), (x, y, k)))
    D, C = [], []
    for i, _ in basis:
        row = []
        for j, sj in basis:
            x, y = entry(i, j)
            z, w = entry(i, sj)
            row.append((x - z, y - w))
        D.append([x for x, _ in row])
        C.append([y for _, y in row])
    assert all(
        D[i][j] == D[j][i] and C[i][j] == C[j][i]
        for i, j in product(range(len(D)), repeat=2)
    )
    return D, C, basis, unit ** (n + 1) // 2


def coeff(**kwargs):
    return {tuple(map(int, key[1:])): Fraction(value) for key, value in kwargs.items()}


def vectors(n):
    """Return (reference, left, right) Dicke coefficients in the order of the paper."""
    if n == 2:
        return [
            coeff(x020=1, x002=1, x011="-1/2"),
            coeff(x200=1, x011="1/4", x101="-1/4", x110="-1/4"),
            coeff(x200=1, x020=1, x110="-1/2"),
        ]
    return [
        coeff(
            x003=-45,
            x012=-21,
            x021=-21,
            x030=-45,
            x102=36,
            x111=28,
            x120=36,
            x201=-78,
            x210=-78,
            x300=468,
        ),
        coeff(
            x003=-153,
            x012=-57,
            x021=-57,
            x030=-153,
            x102=108,
            x111=76,
            x120=108,
            x201=-222,
            x210=-222,
            x300=1332,
        ),
        coeff(
            x003=-15, x012=-61, x021=61, x030=15, x102=66, x120=-66, x201=-66, x210=66
        ),
        coeff(x021=6, x030=15, x111=-4, x120=-7, x201=6, x210=9, x300=-33),
        coeff(x021=21, x030=57, x111=-14, x120=-26, x201=21, x210=33, x300=-120),
    ]


def lower(v, dims, j):
    """Apply the sum of the three lowering operators divided by j."""
    out = defaultdict(Fraction)
    for key, value in v.items():
        for i, x in enumerate(key):
            if x < dims[i]:
                other = list(key)
                other[i] += 1
                out[tuple(other)] += Fraction(x + 1, j) * value
    return {key: value for key, value in out.items() if value}


@cache
def embed(n, label, position):
    if position is None:
        return {i: 1 for i in range(1 << n) if i.bit_count() == label}
    i, j = position
    return {
        x: ((x >> i) & 1) - ((x >> j) & 1)
        for x in range(1 << n)
        if x.bit_count() == label + 1 and ((x >> i) ^ (x >> j)) & 1
    }


def orbit(n, r, h, v, alpha, phase):
    """A list of (type, weight, matrix) for the map X -> weight * M X M^*.
    Matrix keys are unnormalised input Dicke index, then the two binary output words.
    """
    mixed = r != n
    placement = [(i, j) for i in range(n) for j in range(i)] if mixed else [None]
    for ell in range(h + 1):
        assert all(n + n + r - 2 * sum(key) == h - 2 * ell for key in v)
        for slot in placement:
            w = defaultdict(Fraction)
            for (a, b, c), value in v.items():
                f = (-1) ** a * comb(n, a) * value
                for i, x in embed(n, b, None).items():
                    for j, y in embed(n, c, slot).items():
                        w[n - a, i, j] += f * x * y
            square = alpha * (n + 1) / (2 * (h + 1) * comb(h, ell))
            sw = {(a, j, i): val for (a, i, j), val in w.items()}
            if mixed:
                square /= 2 * len(placement)
            if mixed and phase:
                for key, val in sw.items():
                    w[key] += phase * val
                yield mixed, square, w
            else:
                yield mixed, square, w
                yield mixed, square, sw
        v = lower(v, (n, n, r), ell + 1)
    assert not v


def replacement(n):
    """Uniform over the six output spin and magnetic labels for a triple."""
    assert n == 3
    ans = defaultdict(Fraction)
    for slot in [None, (1, 0), (2, 0), (2, 1)]:
        m = n if slot is None else n - 2
        for j in range(m + 1):
            v = embed(n, j, slot)
            d = Fraction(1, 6 * comb(m, j) * (1 if slot is None else 6))
            for x, u in v.items():
                for y, w in v.items():
                    ans[x, y] += d * u * w
    assert sum(ans[x, x] for x in range(8)) == 1
    for x, y in product(range(8), repeat=2):
        u = (x ^ 3) if x & 3 in (1, 2) else x
        v = (y ^ 3) if y & 3 in (1, 2) else y
        assert ans[x, y] == ans[u, v]
    return ans


def channels(n, phase):
    vs = vectors(n)
    if n == 2:
        a, b, c, w = (
            Fraction(23746129, 900000000),
            Fraction(39738629, 375000000),
            Fraction(485176129, 1125000000),
            Fraction(122443871, 1350000000),
        )
        assert a > 0 and c - b * b / a > 0 and w > 0
        u, v, r = vs
        z = {key: u.get(key, 0) + b / a * v.get(key, 0) for key in u.keys() | v.keys()}
        cols = [(2, 2, z, a), (2, 2, v, c - b * b / a), (0, 0, r, w)]
        extra = Fraction(0)
    else:
        weights = [
            Fraction(x, 10212284183634000000000000)
            for x in [
                1030793503209197937409745,
                3537337813586393206677175,
                62981961870011523405912,
                4959283314564276884575136,
                550796304781885879930528,
                71091285622234568001504,
            ]
        ]
        assert min(weights) > 0 and sum(weights) == 1
        norms = [385020, 3132540, 224244, 2844, 37944]
        cols = []
        for r, v, alpha, den in zip([3, 3, 3, 1, 1], vs, weights[:5], norms):
            assert (
                sum(
                    x * x * comb(n, a) * comb(n, b) * comb(r, c)
                    for (a, b, c), x in v.items()
                )
                == den
            )
            cols.append((r, r, v, alpha / den))
        extra = weights[-1]
    maps = [item for r, h, v, alpha in cols for item in orbit(n, r, h, v, alpha, phase)]
    return maps, extra


def check_marginals(n, maps, extra):
    """Compare the two receiver channels to the full physical action, entry by entry."""
    N = 1 << n
    law = replacement(n) if extra else {}
    p, b = (1 + TARGET) / 2, (1 - TARGET) / 2
    phys = defaultdict(Fraction)
    for x, y in product(range(N), repeat=2):
        d = (x ^ y).bit_count()
        for z in range(N):
            if z & (x ^ y):
                continue
            flips = z.bit_count()
            phys[x.bit_count(), x ^ z, y.bit_count(), y ^ z] += (
                TARGET**d * b**flips * p ** (n - d - flips)
            )
    for swap in (False, True):
        output = defaultdict(Fraction)
        for _, mass, W in maps:
            assert mass > 0
            rows = defaultdict(list)
            for (k, i, j), v in W.items():
                if swap:
                    i, j = j, i
                if v:
                    rows[j].append((k, i, v))
            for terms in rows.values():
                for k, i, x in terms:
                    for l, j, y in terms:
                        output[k, i, l, j] += mass * x * y
        for k in range(n + 1):
            for (i, j), val in law.items():
                output[k, i, k, j] += extra * comb(n, k) * val
        assert {k: v for k, v in output.items() if v} == dict(phys)


def coupled(n, basis, maps):
    """Only the terms with two different spin labels survive in this sector."""
    m = len(basis)
    B = [[Fraction(0)] * m for _ in range(m)]
    for mixed, mass, W in maps:
        if not mixed:
            continue
        for i, lhs in enumerate(basis):
            for j, rhs in enumerate(basis):
                for u, (a, b, x) in enumerate(lhs):
                    for z, (c, d, y) in enumerate(rhs):
                        value = W.get((x, b, c), 0) * W.get((y, a, d), 0)
                        if value:
                            B[i][j] += mass * (-1) ** (u + z) * value
    assert all(B[i][j] == B[j][i] for i, j in product(range(m), repeat=2))
    return B


def mean_gram(n, basis, t=TARGET):
    r, p = (1 + t) / 2, (1 - t) / 2
    N = 1 << n
    columns = []
    for pair in basis:
        v = [Fraction(0)] * N
        for sign, (a, b, k) in zip([1, -1], pair):
            d = (a ^ b).bit_count()
            for z in range(N):
                if (a ^ b) & z or (b ^ z).bit_count() != k:
                    continue
                w = z.bit_count()
                v[a ^ z] += sign * t**d * p**w * r ** (n - d - w)
        columns.append(v)
    return [[sum(x * y for x, y in zip(u, v)) for u in columns] for v in columns]


def rational_pivots(D, S, B, level):
    matrix = [
        [d - s - level * (d - b) for d, s, b in zip(dr, sr, br)]
        for dr, sr, br in zip(D, S, B)
    ]
    den = lcm(*(x.denominator for row in matrix for x in row))
    count, last, _ = posdef([[int(den * x) for x in row] for row in matrix])
    assert last != 0
    return count


def direct(n, basis, D, A, S):
    """Recompute each Gram entry by sampling labels algebraically, with no spin algebra."""
    unit = 4 * TARGET.denominator
    site = (TARGET.denominator + 3 * TARGET.numerator,) + (
        TARGET.denominator - TARGET.numerator,
    ) * 3
    N = 1 << n
    m = len(basis)

    def frame(e):
        x = sum((label & 1) << i for i, label in enumerate(e))
        z = sum((label >> 1) << i for i, label in enumerate(e))
        result = []
        for pair in basis:
            v = [0] * N
            for sign, (a, b, k) in zip([1, -1], pair):
                if (b ^ x).bit_count() == k:
                    v[a ^ x] += sign * (-1) ** ((z & (a ^ b)).bit_count() & 1)
            result.append(v)
        return result

    def zero():
        return [[0] * m for _ in range(m)]

    def add_gram(gram, vectors, weight):
        for i, v in enumerate(vectors):
            for j in range(i + 1):
                gram[i][j] += weight * sum(a * b for a, b in zip(v, vectors[j]))

    def accumulate(rows, vectors, weight):
        for row, v in zip(rows, vectors):
            for j, b in enumerate(v):
                row[j] += weight * b

    def weight(e):
        w = 1
        for label in e:
            w *= site[label]
        return w

    frames = {e: frame(e) for e in product(range(4), repeat=n)}
    mean = [[0] * N for _ in range(m)]
    gD, gA, cond = zero(), zero(), zero()
    for e, v in frames.items():
        accumulate(mean, v, weight(e))
        add_gram(gD, v, weight(e))
    add_gram(gA, mean, 1)
    for i in range(n):
        for e in product(range(4), repeat=n - 1):
            mean = [[0] * N for _ in range(m)]
            for label in range(4):
                accumulate(mean, frames[e[:i] + (label,) + e[i:]], site[label])
            add_gram(cond, mean, weight(e))
    for i in range(m):
        for j in range(i + 1):
            assert D[i][j] == Fraction(gD[i][j], unit**n)
            assert A[i][j] == Fraction(gA[i][j], unit ** (2 * n))
            assert S[i][j] == (1 - n) * D[i][j] + Fraction(cond[i][j], unit ** (n + 1))


def verify(n):
    branches = {}
    for phase in (1, 0, -1):
        maps, extra = channels(n, phase)
        check_marginals(n, maps, extra)
        branches[phase] = maps
    print(n, "sites, both receiver marginals agree for all three choices of phase.")
    seen = 0
    gamma = Fraction(343, 1000)
    variance = Fraction(31, 100)
    for charge in range(-n, 2 * n + 1):
        D, C, basis, scale = odd_gram(n, charge)
        if not basis:
            continue
        seen += len(basis)
        cost = [[Fraction(x, scale) for x in row] for row in D]
        # D - defect = (1-n)D + sum_i conditional squared mean.
        S = [
            [Fraction((1 - n) * d + c, scale) for d, c in zip(dr, cr)]
            for dr, cr in zip(D, C)
        ]
        A = mean_gram(n, basis)
        direct(n, basis, cost, A, S)
        B = coupled(n, basis, branches[1])
        assert rational_pivots(cost, S, B, gamma) == len(basis)
        assert rational_pivots(cost, A, B, variance) == len(basis)
        print(
            n,
            "sites, charge",
            charge,
            "dimension",
            len(basis),
            "both positive",
            flush=True,
        )
        if charge == 1:
            negative = coupled(n, basis, branches[-1])
            zero = coupled(n, basis, branches[0])
            assert not any(x for row in zero for x in row)
            assert rational_pivots(cost, S, negative, gamma) < len(basis)
            assert rational_pivots(cost, S, zero, gamma) < len(basis)
            # Distinguish both numerical cutoffs from stronger invalid ones.
            large_g = Fraction(3434 if n == 2 else 3592, 10000)
            large_v = Fraction(3175 if n == 2 else 3109, 10000)
            assert rational_pivots(cost, S, B, large_g) < len(basis)
            assert rational_pivots(cost, A, B, large_v) < len(basis)
            print(
                "Wrong phase, no coherence and both larger constants rejected.",
                flush=True,
            )
    assert seen == (n + 1) * ((1 << (2 * n)) - (1 << (2 * n - 2))) // 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for n in (2, 3):
        verify(n)
