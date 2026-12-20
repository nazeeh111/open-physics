"""Separate lower proof using odd degrees and paired multipliers."""

from fractions import Fraction
from math import isqrt

D = 10**21
U = 10**34
ROUND = Fraction(31, 500000000000)
T = Fraction(149237, 1000000000)


def need(b, msg):
    if not b:
        raise ValueError(msg)


def energy(profiles, values, s, reference, budget=T, tolerance=ROUND):
    h = profiles["H"]
    weights = profiles["weights"]
    total = sum(weights)
    n = len(profiles["heights"][0][0])
    k = profiles["K"]
    need(k == len(reference) and all(len(v) == k for v in values), "table size")
    power = 0
    e = [0] * k
    z = [0] * k
    for w, rows, scores in zip(weights, profiles["heights"], values, strict=True):
        for row in rows:
            for a in row:
                # numerator of the squared value in the one fractional strip
                v = 2 * (a % 4096) - 4096
                power += w * ((2 * h - 1) * 4096**2 + v**2)
        for j, (b, c) in enumerate(scores):
            need(c >= 2 * abs(b), "projection norms")
            e[j] += w * c
            z[j] += w * b
    size = Fraction(power, 4 * h * 4096**2 * n * total)
    scale = total * s * s
    left = size - Fraction(sum(e), 2 * scale)
    charge = 0
    error = 0
    for j in range(k):
        # Bound the two factors separately at resolution U.
        v = 1 + isqrt((U * U * e[j]) // (2 * scale))
        q = 1 + isqrt((U * U * (5 + 8 * j)) >> 84)
        charge += q * (q + 2 * v)
        error += abs(reference[j] * scale - D * z[j])
    allowance = Fraction(charge, U**2)
    diff = Fraction(error, scale * D)
    print("Second table error ceiling in 1e-15", -(-(allowance + diff) * 10**15 // 1))
    print(
        "Second omitted energy in 1e-12",
        (left - allowance) * 10**12 // 1,
        -(-(left + allowance) * 10**12 // 1),
    )
    need(allowance + diff < tolerance, "coefficient error")
    need(left + allowance < budget, "omitted energy")
    return left - allowance, left + allowance


def polynomials(t, stop):
    # Eliminate the intervening even degree. Errors are charged in the full recurrence.
    x = 0
    y = U * t // D
    yield y
    v = t * t
    w = D**2
    for n in range(1, stop, 2):
        a = (2 * n + 3) * (2 * n - 1) * (2 * n + 1) * v
        b = ((2 * n - 1) * (n + 1) ** 2 + (2 * n + 3) * n * n) * w
        r = (2 * n + 3) * n * (n - 1) * w
        d = (n + 2) * (n + 1) * (2 * n - 1) * w
        x, y = y, ((a - b) * y - r * x + d // 2) // d
        yield y


def filter_law(p, law, c, limit, budget=T, allowance=ROUND):
    need(type(p) is int and p > limit > 2 * len(c) and limit % 2, "cutoff")
    w = sum(v for x, v in law)
    need(
        w > 0
        and all(
            type(v) == int and v > 0 and type(x) == int and -D <= x <= D for x, v in law
        ),
        "atoms",
    )
    seq = [polynomials(x, limit) for x, v in law]
    coef = [v for x, v in law]
    b = (p * U + p // 2) // (p + 2)
    charge = largest = 0
    for j, row in enumerate(zip(*seq, strict=True)):
        n = 2 * j + 1
        if j:
            top = b * (p + 1 - n) * (p + 2 - n)
            den = (p + n) * (p + 1 + n)
            b = (top + den // 2) // den
        m = sum(v * x for v, x in zip(coef, row, strict=True))
        gap = U * w * (n**3 + n)
        if j == 0:
            score = c[0] * (m * b - gap)
        elif j < len(c):
            charge += abs(c[j]) * (abs(m * b) + gap)
        else:
            largest = max(largest, abs(m * b) + gap)
    need(n == limit, "incomplete recurrence")
    scale = w * U**2
    tail = max(largest, (b + limit) * w * U)
    bound = (
        Fraction(score - charge, D * scale) - budget * Fraction(tail, scale) - allowance
    )
    print(
        "Paired pass first floor, residual and tail multiplier ceilings times 1e17",
        score * 10**17 // (D * scale),
        -(-charge * 10**17 // (D * scale)),
        -(-tail * 10**17 // scale),
    )
    print("Second lower times 1e15", bound * 10**15 // 1)
    return (
        Fraction(score, D * scale),
        Fraction(charge, D * scale),
        Fraction(tail, scale),
        bound,
    )
