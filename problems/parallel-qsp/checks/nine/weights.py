"""Exact outward intervals for the sample-operator row and small exceptions."""

from fractions import Fraction as Q
from math import ceil, factorial, floor


def need(h, reason):
    if not h:
        raise ValueError(reason)


def thin(a, b):
    s = 10**20
    return Q(floor(a * s), s), Q(ceil(b * s), s)


def point(x):
    return Q(x), Q(x)


def add(x, y):
    return thin(x[0] + y[0], x[1] + y[1])


def mul(x, y):
    v = [a * b for a in x for b in y]
    return thin(min(v), max(v))


def inv(x):
    need(x[0] * x[1] > 0, "zero divisor")
    return thin(1 / x[1], 1 / x[0])


def atan_inv(n):
    lo = sum(Q((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(20))
    return thin(lo, lo + Q(1, 41 * n**41))


PI = add(mul(point(16), atan_inv(5)), mul(point(-4), atan_inv(239)))


def trig(t, cosine=False):
    """Reduce the argument in half turns and use the midpoint slope bound."""
    q = (t + 1) % 2 - 1
    x = q * sum(PI) / 2
    start = 0 if cosine else 1
    z = sum((-1) ** (j // 2) * x**j / factorial(j) for j in range(start, 31, 2))
    err = abs(q) * (PI[1] - PI[0]) / 2 + PI[1] ** 31 / factorial(31)
    return thin(z - err, z + err)


def log_point(x):
    need(x > 0, "log domain")
    z = (x - 1) / (x + 1)
    # Every summand is trimmed independently after forming the exact power.
    total = point(0)
    for j in range(1, 201, 2):
        total = add(total, point(2 * z**j / j))
    err = 2 * abs(z) ** 201 / (201 * (1 - z * z))
    return thin(total[0] - err, total[1] + err)


def test_operator():
    need(Q("3.14159265358979") < PI[0] < PI[1] < Q("3.14159265358980"), "pi")
    logs = []
    for j in range(12):
        a, b = trig(Q(2 * j - 1, 24))
        need(a * b > 0, "sine crosses zero")
        l, h = sorted((abs(2 * a), abs(2 * b)))
        logs.append((log_point(l)[0], log_point(h)[1]))
    diag = side = point(0)
    for k, n in [(1, 182), (3, 567), (5, 822)]:
        den = point(0)
        for j, b in enumerate(logs):
            den = add(den, mul(b, trig(Q((2 * j - 1) * k, 12), True)))
        q = mul(mul(point(-1), trig(Q(k, 12), True)), inv(den))
        need(Q(n, 1000) < q[0] <= q[1] < Q(n + 1, 1000), "reciprocal interval")
        diag = add(diag, q)
        side = add(side, mul(q, trig(Q(k, 6), True)))
    need(diag[1] / 3 < Q("0.526") and side[1] / 3 < Q("-0.180"), "six-point bounds")
    need(log_point(Q(11))[1] * Q("0.406") < 1, "adjacent pair")
    need(log_point(Q(11, 4))[1] * Q("0.526") < Q(2, 3), "odd powers")
    print("Six-point upper bounds", diag[1] / 3, side[1] / 3)


def test_alternating():
    for m, x, b in [(5, Q(11, 20), Q("3.46")), (7, Q(0), Q("4.45"))]:
        k = Q(2 ** (m - 1))
        for j in range(m):
            r = trig(Q(2 * j + 1, 2 * m), True)
            a = add(point(1 if j % 2 else x), mul(point(-1), r))
            need(a[0] * a[1] > 0, "vanishing test")
            k *= min(map(abs, a))
        need(k > b, "alternating split")
    h = Q(1, 18)
    need(
        trig(3 * h)[0] * trig(7 * h)[0] > Q("3.53") * trig(h)[1] * trig(5 * h)[1],
        "sine ratio at nine",
    )
    print("Alternating lists at orders 5, 7 and 9 checked.")


def test_trials():
    def trials(a, err):
        return ceil(Q("7.378") * a**2 / (Q("0.01") - err) ** 2)

    need(trials(9, 0) == 5976180 and trials(Q(19, 2), 0) == 6658645, "three-root rule")
    need(trials(1, Q(3, 8 * 2984)) == 75670, "identical-filter rule")
    p = 2985
    cost = 1 + Q(2, (p - 1) * 2**p) + Q(4 * (7 * (p - 1) - p), (p - 1) * 4**p)
    need(trials(cost, Q(3, 8 * p)) == 75670 and trials(cost, 0) == 73781, "signed rule")
    for lo, runs in [(3532373564010, 11486962), (3532373358431, 11486959)]:
        for b in (lo, lo + 1):
            need(trials(Q(b, 10**12) ** 2, 0) == runs, "nine-root rule")
    print("Direct, signed and spectral trial ceilings checked by fractions.")


if __name__ == "__main__":
    test_operator()
    test_alternating()
    test_trials()
