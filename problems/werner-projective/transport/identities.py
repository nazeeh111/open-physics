"""Independent quadrature and filter calculations using polynomial identities."""

from fractions import Fraction as Rat
from math import comb, factorial, isqrt

B = 10**80
H = 10**70
K = 8192
DEG = tuple(range(1, 22, 2))


def rat(a, b=1):
    assert b > 0
    return (a * B // b, -(-a * B // b))


def plus(x, y):
    return (x[0] + y[0], x[1] + y[1])


def minus(x, y):
    return (x[0] - y[1], x[1] - y[0])


def mul(x, y):
    p, q = x
    a, b = y
    t = (p * a, p * b, q * a, q * b)
    return min(t) // B, -(-max(t) // B)


def inv(x):
    assert x[0] > 0
    return B**2 // x[1], -(-(B**2) // x[0])


def times(x, n, d=1):
    assert d > 0
    a, b = x[0] * n, x[1] * n
    return min(a, b) // d, -(-max(a, b) // d)


def radical(x):
    assert 0 <= x[0] <= x[1]
    return isqrt(B * x[0]), 1 + isqrt(B * x[1])


U = rat(1)
O = rat(0)


def pi_interval():
    def atan(m):
        s = sum(Rat((-1) ** j, (2 * j + 1) * m ** (2 * j + 1)) for j in range(150))
        return s

    p = 4 * (atan(2) + atan(3))
    r = p + 8 * Rat(1, 2**301)
    return int(B * p), int(B * r) + 1


P = pi_interval()


def trig(q):
    # 0 <= q < 1. Taylor polynomials through degree 71, then a common error.
    assert 0 <= q[0] <= q[1] < B
    pair = [O, O]
    v = U
    for j in range(72):
        pair[j % 2] = plus(pair[j % 2], times(v, (-1) ** (j // 2)))
        v = times(mul(q, v), 1, j + 1)
    assert v[1] < 10
    return tuple(plus(a, (-v[1], v[1])) for a in pair)


def multiply(z, w):
    a, b = z
    c, d = w
    return minus(mul(a, c), mul(b, d)), plus(mul(b, c), mul(a, d))


def quadrature():
    # Evaluate the cosine series at all odd half steps by a complex FFT.
    root = trig(times(P, 1, 2 * K))
    unit = (U, O)
    roots = []
    for i in range(4 * K):
        roots.append(unit)
        unit = multiply(unit, root)
    assert unit[0][0] <= B <= unit[0][1] and unit[1][0] <= 0 <= unit[1][1]

    def butterfly(values, stride):
        if len(values) == 1:
            return values
        a = butterfly(values[0::2], 2 * stride)
        b = butterfly(values[1::2], 2 * stride)
        lo, hi = [], []
        for j, (v, u) in enumerate(zip(a, b)):
            y = multiply(u, roots[4 * j * stride])
            lo.append((plus(v[0], y[0]), plus(v[1], y[1])))
            hi.append((minus(v[0], y[0]), minus(v[1], y[1])))
        return lo + hi

    values = [(U, O)]
    for j in range(1, K // 2):
        values.append(tuple(times(x, -2, 4 * j * j - 1) for x in roots[2 * j]))
    values.extend([(O, O)] * (K // 2))
    x = butterfly(values, 1)
    for j in range(K // 2):
        w = times(x[j][0], 2, K)
        assert w[0] > 0
        yield *roots[2 * j + 1], w


def endpoint(n, a, top=False):
    # Exact numerator sequence j! H^j P_j(a/H).
    prev, v = 1, a
    h2 = H * H
    for j in range(1, n):
        prev, v = v, (2 * j + 1) * a * v - j * j * h2 * prev
        if top:
            assert v > 0
    return v, prev


def root(n, a, idx=None):
    assert 0 < a < H - 1
    v, prev = endpoint(n, a)
    w, _ = endpoint(n, a + 1, idx is None)
    assert v * w < 0
    if idx is not None:
        assert v * (-1) ** idx < 0
    return (a * (B // H), (a + 1) * (B // H)), prev


def heights(hints):
    fac = H**415 * factorial(415)
    last = H
    for j, a in enumerate(hints):
        assert a + 1 < last
        last = a
        x, previous = root(416, a, j)
        radius = minus(U, mul(x, x))
        err = 415 * 416 // 2 * (B // H)
        p = plus(rat(previous, fac), (-err, err))
        weight = times(mul(radius, inv(mul(p, p))), 2, 416 * 416)
        yield x, radical(radius), weight


def legendre_coeff(l, m=0):
    # Coefficients of 2^l times the m-th derivative.
    for j in range((l - m) // 2 + 1):
        k = l - 2 * j
        c = (-1) ** j * comb(l, j) * comb(2 * l - 2 * j, l) * comb(k, m) * factorial(m)
        yield k - m, c


def filter_table(n, hint):
    x, _ = root(n, hint)
    # Ordinary Legendre coefficients of t^k P_n. Extract the P_n component.
    d = {n: Rat(1)}
    moment = []
    for k in range(20):
        moment.append(d.get(n, Rat(0)) / (2 * n + 1))
        q = {}
        for i, a in d.items():
            for j in (i - 1, i + 1):
                q[j] = q.get(j, Rat(0)) + a * max(i, j) / (2 * i + 1)
        d = q
    table = {}
    for l in DEG:
        terms = [Rat(0)] * (l + 1)
        for j, c in legendre_coeff(l):
            terms[j] += c
            for i in range(j - 1):
                f = c * (j - i - 1) * moment[i]
                terms[j - 2 - i] += f
                terms[j - i] -= f
        v = O
        for t in reversed(terms):
            v = plus(mul(x, v), rat(t.numerator, t.denominator))
        table[l] = times(v, 1, 2**l)
    assert table[1] == x
    return table


def angular(m):
    if m == 0:
        return U, O
    # For |s|<=1/2 the interpolated unit frequency is a+b*s^2+i*d*s.
    q = times(P, m, 416)
    c, d = trig(q)
    a, b = times(plus(times(U, 3), c), 1, 4), minus(c, U)
    norm = plus(mul(a, a), times(plus(times(mul(a, b), 2), mul(d, d)), 1, 12))
    norm = plus(norm, times(mul(b, b), 1, 80))
    # Integrate the Taylor series of exp(-iqs) against this polynomial.
    v = U
    h = O
    for j in range(72):
        if j % 2 == 0:
            r = plus(times(a, 1, j + 1), times(b, 1, 4 * (j + 3)))
        else:
            r = times(d, 1, 2 * (j + 2))
        h = plus(h, times(mul(r, v), (-1) ** (j // 2)))
        v = times(mul(v, q), 1, 2 * (j + 1))
    h = plus(h, (-v[1], v[1]))
    return h, minus(norm, mul(h, h))


def harmonic_data():
    return {
        (m, l): (
            radical(rat((2 * l + 1) * factorial(l - m), factorial(l + m))),
            list(legendre_coeff(l, m)),
        )
        for l in DEG
        for m in range(l + 1)
    }


DER = harmonic_data()


def factors(x, r):
    z, y = [U], [U]
    for j in range(21):
        z.append(mul(z[-1], x))
        y.append(mul(y[-1], times(r, -1)))
    out = {}
    for (m, l), (f, terms) in DER.items():
        a, b = 0, 0
        for i, c in terms:
            p, q = z[i]
            if c < 0:
                p, q = q, p
            a += p * c
            b += q * c
        out[m, l] = times(mul(mul((a, b), y[m]), f), 1, 2**l)
    return out
