"""Finite checks for Tilted moments and sparse encodings for Bell transmission.

All asserted arithmetic is integer or rational. Square roots are enclosed
by integer division, arctangents by the alternating series, and the finite
spin sum by rounding each group mass down before summation.
"""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, factorial, isqrt, prod

TARGET = F(10127, 15000)
UNIT = 10**14


def triple(t):
    return t * t, (1 + t) / 2, (1 - t) / 2


def bounds(d, G, P, W):
    x, z = G / P, 1 - W / P
    first = G / (P + (d - 1) * W)
    second = (1 + (d - 1) * x * sum(z**k for k in range(d + 1))) / (d * d)
    assert first <= second <= 1
    delta = (d - (d - 1) * z) * (1 + (d - 1) * sum(z**k for k in range(d + 1))) - d * d
    assert delta == (d - 1) * z * z * (
        sum(z**k for k in range(d - 1)) - (d - 1) * z ** (d - 1)
    )
    return first, second


def finite(d, m, t):
    """Bell score for the unregularized partial inverse decoder.

    v is the single-excitation letter |1>, u is |0>, X=|1><0|.
    R=diag(a,b)^(dm). The received matrix unit i,j equals
        delta_ij L_i R + (t/a)^2 A_i R A_j*
    with L_i=(b+2t n_i/m)/a for Hamming count n_i in group i.
    A_i is sum(X)/sqrt(m). In each spin block the state has total
    weight count n, angular momentum m/2-k. w/m and p/m are eigenvalues
    of A_i A_i* and A_i* A_i. Put M=sum_i w_i/m. The receiver pulls the
    logical matrix unit i,j back to M^(-1/2) A_i A_j* M^(-1/2), completed
    on the kernel by delta_ij I/d. Applying the raising map to group i
    changes the eigenvalue of M by (m-2n_i)/m, so the trace on the
    coherent part of the output equals the square of a scalar sum.
    """
    top, denom = t.numerator, t.denominator
    a, b = denom + top, denom - top  # common denominator 2*denom
    rows = []
    for k in range(m // 2 + 1):
        count = comb(m, k) - (comb(m, k - 1) if k else 0)
        for n in range(k, m - k + 1):
            weight = count * a ** (m - n) * b**n
            if weight:
                w, p = (n - k) * (m - k - n + 1), (n - k + 1) * (m - k - n)
                assert p - w == m - 2 * n
                rows.append((weight, w, p, b * m + 4 * top * n))
    total = (2 * denom) ** m
    assert sum(r[0] for r in rows) == total
    assert sum(weight * w for weight, w, p, l in rows) * (2 * denom) == total * b * m
    assert sum(weight * p for weight, w, p, l in rows) * (2 * denom) == total * a * m
    assert sum(weight * l for weight, w, p, l in rows) * denom == total * m * (
        a * denom - 2 * top * top
    )
    low, high, mass = 0, 0, 0
    for group in combinations_with_replacement(rows, d):
        times = factorial(d) // prod(factorial(group.count(r)) for r in set(group))
        prob = times * prod(r[0] for r in group)
        M = sum(r[1] for r in group)
        if M:
            c = sum(l * w for _, w, _, l in group)
            div = a * m * M
        else:
            c = sum(r[3] for r in group)
            div = a * m * d
        # Each raising amplitude is (p/m)/sqrt((M+p-w)/m).
        terms = [
            isqrt((p * p * UNIT * UNIT) // (m * (M + p - w)))
            for _, w, p, _ in group
            if p
        ]
        lo, hi = sum(terms), sum(terms) + len(terms)
        low += prob * ((c * UNIT) // div + (4 * top * top * lo * lo) // (a * a * UNIT))
        high += prob * (
            (c * UNIT + div - 1) // div
            + (4 * top * top * hi * hi + a * a * UNIT - 1) // (a * a * UNIT)
        )
        mass += prob
    assert mass == total**d
    out = F(low, mass * d * d * UNIT), F(high, mass * d * d * UNIT)
    assert 0 <= out[0] <= out[1] <= 1 + F(1, 10**11)
    assert out[1] - out[0] < F(1, 10**11)
    return out


def atan(x, count=46):
    assert 0 <= x < 1 and count % 2 == 0
    z = sum((-x * x) ** j / (2 * j + 1) for j in range(count))
    return x * z, x * z + x ** (2 * count + 1) / (2 * count + 1)


def angle(t):
    g = 1 / t
    r = (1 - t * t) / (t * t)
    assert 1 < g < 2 and 1 < r < 1 + g
    z2 = r * r - 1
    unit = 10**24
    trunc = isqrt((unit * unit * z2.numerator) // z2.denominator)
    low, high = F(trunc, unit), F(trunc + 1, unit)
    assert low * low <= z2 < high * high
    a, b = atan(F(1, 5))
    c, d = atan(F(1, 239))
    lo_pi, hi_pi = 16 * a - 4 * d, 16 * b - 4 * c
    m = 2 / (z2 + g * (g + 2))
    lo_den = lo_pi / 2 - atan(high)[1]
    hi_den = hi_pi / 2 - atan(low)[0]
    assert 0 < lo_den < hi_den
    return atan(m * low)[0] / hi_den, atan(m * high)[1] / lo_den


def excitation(t):
    a, b = (1 + t) / 2, (1 - t) / 2
    A = t * t / b
    C = a + A
    # The unique nontrivial block in the transposed Choi matrix.
    assert C - 1 == A - b > 0
    assert b * (b + C - 1) == t * t
    assert b * (b + (C - 1) / 2) < t * t
    # The coincident-site correction after reversing two normalized letters.
    gamma = t * t / (a * b)
    assert b / a - gamma <= a / b
    assert gamma * a == A
    for n in range(1, 6):
        for xs in product(range(2), repeat=n):
            # Tensor trace inflation on each basis word.
            val = F(1)
            for bit in xs:
                val *= a + b + (C - 1) * bit
            assert val == C ** sum(xs)
    # Direct finite decoder on the d distinct one-excitation words.
    for d in [2, 3, 4, 6, 10, 16]:
        pair = sum(
            comb(d - 2, j) * a ** (d - 2 - j) * b**j / (j + 1) for j in range(d - 1)
        )
        off = F(d - 1, d) * t * t * pair
        assert off == A * (1 - a ** (d - 1)) / d
        # A diagonal word is detected when the marked bit is 1. Then a
        # uniformly selected 1 guesses the transmitted letter. On vacuum
        # the receiver guesses uniformly among all d possible letters.
        diag = a * sum(
            comb(d - 1, j) * a ** (d - 1 - j) * b**j / (j + 1) for j in range(d)
        )
        diag += b * a ** (d - 1) / d
        score = off + diag / d
        assert off < score <= A / d + a / (b * d * d)
        assert score == A / d + a / (b * d * d) - a ** (d - 1) * (d * t * t + t) / (
            b * d * d
        )
        assert score <= C / d
        if t == TARGET:
            print(
                f"d={d:2d}  score={float(score):.12f}  d times score={float(score * d):.12f}"
            )
    return A, C


def weights(m, a, b):
    term = a**m
    yield term
    for k in range(m // 2):
        term, rem = divmod(
            term * (m - 2 * k - 1) * (m - k + 1) * b, (m - 2 * k + 1) * (k + 1) * a
        )
        assert rem == 0
        yield term


def gain(d, m, t, direct=False):
    a, b = t.denominator + t.numerator, t.denominator - t.numerator
    total = (a + b) ** m
    scale = 10**24
    w = [term * scale // total for term in weights(m, a, b)]
    mass = sum(w)
    cdf = 0
    maxnum = (len(w) - 1) * mass**d
    for x in w[:-1]:
        cdf += x
        maxnum -= cdf**d
    mean = sum(k * x for k, x in enumerate(w)) * mass ** (d - 1)
    num = maxnum - mean
    assert num >= 0 and mass <= scale
    lo = F(4 * t.numerator * num, a * m * d * d * scale**d)
    # Single-group rounding removes at most len(w)/scale of mass.
    # The full mass loss is bounded by a union bound. The maximum minus
    # arithmetic mean lies in [0, floor(m/2)].
    hi = lo + F(4 * t.numerator * (m // 2) * d * len(w), a * m * d * d * scale)
    assert hi - lo < F(1, 10**18)
    if direct:
        raw = [
            (comb(m, k) - (comb(m, k - 1) if k else 0)) * a ** (m - k) * b**k
            for k in range(m // 2 + 1)
        ]
        assert raw == list(weights(m, a, b))
        acc = 0
        for ks in product(range(len(w)), repeat=d):
            term = d * max(ks) - sum(ks)
            for k in ks:
                term *= raw[k]
            acc += term
        exact = F(4 * t.numerator * acc, a * m * d**3 * total**d)
        assert lo <= exact <= hi
    return lo, hi


def root(x):
    scale = 10**24
    n = isqrt(x.numerator * scale**2 // x.denominator)
    assert (
        n * n * x.denominator <= x.numerator * scale**2 < (n + 1) ** 2 * x.denominator
    )
    return F(n, scale), F(n + 1, scale)


def check_printed(lo, hi, digits):
    # Require the whole enclosure to round to the displayed number.
    center = F(digits)
    half = F(1, 2 * 10 ** len(digits.split(".")[1]))
    assert center - half < lo <= hi < center + half, (float(lo), float(hi), digits)


def table(d, score, coefficient, scaled):
    t = TARGET
    a, b = (1 + t) / 2, (1 - t) / 2
    _, limit = bounds(d, *triple(t))
    check_printed(limit, limit, score)
    # Machin formula. For d = 2 or 3 the expected maximum of standard
    # normals is c/sqrt(pi) with c = 1 or 3/2 respectively.
    l1, u1 = atan(F(1, 5))
    l2, u2 = atan(F(1, 239))
    low_pi, high_pi = 16 * l1 - 4 * u2, 16 * u1 - 4 * l2
    c = {2: F(1), 3: F(3, 2)}[d]
    factor = (1 - b / a) ** d * (2 * t / a) * c / d**2
    low = factor * root(a * b / high_pi)[0]
    high = factor * root(a * b / low_pi)[1]
    check_printed(low, high, coefficient)
    for m in (2, 8, 16):
        gain(d, m, t, direct=True)
    m = 16384
    v1, v2 = gain(d, m, t)
    assert isqrt(m) ** 2 == m
    check_printed(v1 * isqrt(m), v2 * isqrt(m), scaled)
    print(f"d={d}  score={score}  coefficient={coefficient}  scaled gain={scaled}")


def central_sector(d, level):
    # Verify saturation of the variational bound at x_{i,r}=r_i/level.
    # For the Cauchy--Schwarz equality, p_i/x_i equals t*level
    # at every contributing edge. The count is independent of t.
    total = F(0)
    for q in product(range(level), repeat=d):
        if sum(q) != level - 1:
            continue
        p = [TARGET * (x + 1) for x in q]
        x = [F(y + 1, level) for y in q]
        assert all(px / xx == TARGET * level for px, xx in zip(p, x))
        total += sum(p) * sum(x)
    assert total == TARGET * (level - 1 + d) * comb(level + d - 1, d - 1)


def main():
    for d, level in product(range(2, 5), range(1, 7)):
        central_sector(d, level)
    s_l, s_u = angle(TARGET)
    assert F("0.231249261133") < s_l < s_u < F("0.231249261134")
    print("0.231249261133 < S < 0.231249261134")
    for d, a, b, r in product(range(2, 12), range(1, 7), range(7), range(7)):
        if b <= a and r <= a:
            bounds(d, F(r, 7), F(a, 7), F(b, 7))
    for t in [F(1, 2), F(2, 3), TARGET, F(3, 4), F(9, 10)]:
        A, C = excitation(t)
        if t == TARGET:
            assert A == F(102556129, 36547500)
            assert C == F(177556129, 48730000)
    for d, m, t in product([2, 3], [1, 2, 4], [F(0), F(1, 3), F(2, 3), TARGET, F(1)]):
        lo, hi = finite(d, m, t)
        if t in (0, 1):
            assert lo <= (F(1, d * d) if not t else 1) <= hi
    table(2, "0.58411335", "0.05449452", "0.05448976")
    table(3, "0.47143779", "0.02928409", "0.02930426")
    print("All finite identities, negative controls and table enclosures passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
