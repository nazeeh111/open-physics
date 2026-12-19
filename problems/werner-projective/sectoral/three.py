"""A four-pair solution for the traces of degrees one, three and five."""

from fractions import Fraction as Q
from itertools import permutations
from math import comb

ROWS = ((73, -3), (75, -3), (669, -717, 989, -803, 264), (671, -717, 989, -803, 264))
TARGET = (1, Q(173, 250), 0, 0)


def need(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def height_test(c):
    # h(d) = d * sum c[j] * d^(2j) / 1000. Bounds in degree nine.
    for i in range(10):
        a = sum(Q(v * comb(i, 2 * j + 1), comb(9, 2 * j + 1)) for j, v in enumerate(c))
        need(0 <= a <= 500, "height controls")


def traces(c, m):
    # Powers of h and d*h^k via even moments of cos(theta).
    height_test(c)
    row = [1]
    ev = {0: Q(1)}
    odd = {}
    for k in range(1, 60):
        tmp = [0] * (len(row) + len(c) - 1)
        for i, x in enumerate(row):
            for j, y in enumerate(c):
                tmp[i + j] += x * y
        row = tmp
        if k % 2 == 0 and k > 6:
            continue
        off = (k + 1) // 2
        t = off + len(row) - 1
        a = sum(
            r * comb(2 * (off + j), off + j) * 4 ** (len(row) - 1 - j)
            for j, r in enumerate(row)
        )
        (odd if k % 2 else ev)[k] = Q(a, 4**t * 1000**k)
    P = 1 - ev[2]
    R = 1 - 6 * ev[2] + 5 * ev[4]
    T = 1 - 15 * ev[2] + 35 * ev[4] - 21 * ev[6]
    Y = K = V = Q(0)
    b = e = Q(1)
    # Terms j=0,...,28 in the two binomial series.
    for j in range(29):
        k = 2 * j + 1
        Y += b * odd[k] / k
        K += b * (odd[k] / k - 9 * odd[k + 2] / (k + 2))
        V += e * odd[k] / k
        b *= Q(2 * j - 3, 2 * j + 2)
        e *= Q(2 * j - 5, 2 * j + 2)
    # Each primitive error is at most 2*4^-29, since |1-9z^2|<=5/4.
    need(max(abs(Y), abs(K), abs(V)) <= 1, "binomial primitive")
    return (
        Q(1),
        3 * P**2 / 4,
        7 * R**2 / 64 - (35 * Y**2 / 8 if m == 3 else 0),
        11 * T**2 / 256 - (385 * K**2 / 128 if m == 3 else 693 * V**2 / 128),
    )


def first():
    # Invert a rational center and bound the inverse perturbation in the max norm.
    C = [traces(c, m) for c, m in zip(ROWS, [5, 5, 3, 3], strict=True)]
    eps = Q(24, 4**29)
    B = [list(r) + [Q(i == j) for j in range(4)] for i, r in enumerate(zip(*C))]
    for i in range(4):
        k = next(j for j in range(i, 4) if B[j][i])
        B[k], B[i] = B[i], B[k]
        B[i] = [x / B[i][i] for x in B[i]]
        for j in range(4):
            if j != i:
                B[j] = [x - B[j][i] * y for x, y in zip(B[j], B[i])]
    H = [r[4:] for r in B]
    for i, row in enumerate(H):
        for j, c in enumerate(C):
            need(sum(x * y for x, y in zip(row, c)) == int(i == j), "inverse")
    w = [sum(x * y for x, y in zip(r, TARGET)) for r in H]
    delta = 4 * eps * max(sum(map(abs, r)) for r in H)
    need(0 < delta < 1, "perturbation")
    err = max(map(abs, w)) * delta / (1 - delta)
    need(min(w) > err, "negative mixture weight")
    p = sum(w[2:])
    need(
        Q(".39583830") < p - 2 * err <= p + 2 * err < Q(".39583832"), "three trace mass"
    )
    need(err < Q(1, 10**9), "error report")
    print("Three traces, first pass. Weight error below 10^-9", flush=True)
    return p - 2 * err, p + 2 * err


def spectrum(c, m):
    # h(cos theta) as a Laurent polynomial, scaled by 1000 * 2^9.
    height_test(c)
    a = {}
    base = 512000
    for i, v in enumerate(c):
        n = 2 * i + 1
        for k in range(n + 1):
            j = n - 2 * k
            a[j] = a.get(j, 0) + v * comb(n, k) * 2 ** (9 - n)
    need(all(a[j] == a[-j] for j in a), "cosine expansion")
    odd = {}
    even = {}
    s = {0: 1}
    for k in range(1, 91):
        u = {}
        for i, b in s.items():
            for j, r in a.items():
                u[i + j] = u.get(i + j, 0) + b * r
        s = u
        if k % 2:
            # Multiplication by cos theta takes the mean of the two adjacent coefficients.
            odd[k] = Q(s[1], base**k)
        else:
            even[k] = Q(s[0], base**k)
    # Primitive from arcsine and square root. Use 43 terms of each series.
    arcs = radical = cube = W = Q(0)
    for j in range(43):
        n = 2 * j + 1
        w = Q(comb(2 * j, j), 4**j)
        arcs += w * odd[n] / n
        r = w / (1 - 2 * j)
        radical += r * odd[n]
        cube += r * odd[n + 2]
        W += r * (odd[n] - 2 * odd[n + 2] + odd[n + 4])
    G = (3 * arcs + 5 * radical - 2 * cube) / 8
    k = (3 * W - G) / 2
    v = (W + 5 * G) / 6
    need(max(abs(G), abs(k), abs(v)) <= 1, "elementary primitive")
    d1 = Q(3, 4) * (1 - even[2]) ** 2
    d3 = 7 * ((-1 + 6 * even[2] - 5 * even[4]) / 8) ** 2
    d5 = 11 * ((1 - 15 * even[2] + 35 * even[4] - 21 * even[6]) / 16) ** 2
    if m == 5:
        d5 -= Q(22 * comb(10, 5), 4**5) * v**2
    else:
        d3 -= Q(14 * comb(6, 3), 4**3) * G**2
        d5 -= Q(44, 40320) * (Q(105, 2) * k) ** 2
    return [Q(1), d1, d3, d5]


def determinant(mat):
    value = 0
    for p in permutations(range(4)):
        sign = (-1) ** sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4))
        a = sign
        for j, i in enumerate(p):
            a *= mat[j][i]
        value += a
    return value


def second():
    # Work on the transpose. Replacement of a row gives a Cramer numerator.
    A = [spectrum(c, 5 if i < 2 else 3) for i, c in enumerate(ROWS)]
    unit = 10**23
    err = Q(2, unit)
    need(Q(80, 4**43) < Q(1, unit), "primitive tail")
    B = [[x * unit // 1 for x in r] for r in A]
    target = [int(y * unit) for y in TARGET]
    need(all(Q(x, unit) == y for x, y in zip(target, TARGET)), "target grid")
    need(max(abs(b) for r in B for b in r) <= unit, "entry bound")
    # Both the exact trace matrix and its center have entries of magnitude <=1.
    # The 24 determinant terms each have absolute error <=4*err.
    margin = 96 * err * unit**4
    D = determinant(B)
    sign = 1 if D > 0 else -1
    D = abs(D)
    need(D > margin, "nonsingularity")
    z = [sign * determinant(B[:i] + [target] + B[i + 1 :]) for i in range(4)]
    need(min(z) > margin, "strictly positive Cramer weights")
    p = sum(z[2:])
    lo = (p - 2 * margin) / (D + margin)
    hi = (p + 2 * margin) / (D - margin)
    need(Q(".39583830") < lo <= hi < Q(".39583832"), "Cramer probability")
    print("Three traces, second pass. Positive Cramer weights verified.", flush=True)
    return lo, hi
