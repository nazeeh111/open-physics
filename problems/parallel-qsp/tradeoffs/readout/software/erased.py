"""Independent tests of the erased cycle proof. Standard library only.

The channel equalities, transcript checks, and scalar bracketing use exact
rational arithmetic. The final scan over all row types is numerical.
"""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import exp, factorial, hypot, isqrt, log, log1p, prod, sqrt


def peak(q):
    return F(q - 1, q) ** (q - 1) / q


def pair(q):
    return F(q - 2, q) ** (q - 2) * F(2, q) ** 2


def exact_norm(q, a, b):
    if not a or not b:
        return 4 ** (a + b)
    if a == b == 1:
        return pair(q)
    if a + b == q:
        return F(2 * a, q) ** (2 * a) * F(2 * b, q) ** (2 * b)
    raise ValueError("Test requires q<=3 or k=2")


def weight(q, a, b, x):
    return x ** (2 * (q - a - b)) * (1 - x) ** (2 * a) * (1 + x) ** (2 * b)


def tables(q, k):
    options = [(a, b) for a in range(min(q, k // 2) + 1) for b in range(min(q - a, k // 2) + 1)]
    for t in combinations_with_replacement(options, k):
        if tuple(map(sum, zip(*t))) == (k // 2, k // 2):
            yield t


def channel(q, table, spectrum):
    k = len(table)
    p = peak(q)
    target = sum((x ** (2 * q - 1) * (1 - x * x) / p) ** k for x in spectrum)
    gains = [exact_norm(q, a, b) for a, b in table]
    cost = prod(gains) / p**k
    local = [[x * weight(q, a, b, x) / M for x in spectrum] for (a, b), M in zip(table, gains)]
    masses = []
    constant = 0
    for indices in product(range(len(spectrum)), repeat=k):
        value = prod(v[i] for i, v in zip(indices, local))
        masses.append(value)
        if len(set(indices)) == 1:
            constant += value
    success = sum(masses)
    if not (0 <= constant <= success < 1):
        raise ArithmeticError("0 <= constant <= success < 1")
    if not (success == prod(sum(v) for v in local)):
        raise ArithmeticError("success == prod(sum(v) for v in local)")
    if not (constant == target / cost):
        raise ArithmeticError("constant == target / cost")
    moments = (
        cost / p**k * prod(sum(x * weight(q, a, b, x) for x in spectrum) for a, b in table)
    )
    if not (moments == cost**2 * success):
        raise ArithmeticError("moments == cost**2 * success")
    observed = [1 - success, (success + constant) / 2, (success - constant) / 2]
    if not (sum(observed) == 1):
        raise ArithmeticError("sum(observed) == 1")
    return observed, [1 - success] + masses, moments


def affinity(left, right):
    # Enclose the sum of square roots with absolute error at most len(left)*2^-190.
    scale = 1 << 190
    total = 0
    for x, y in zip(left, right):
        u = x * y
        total += isqrt((u.numerator * scale**2) // u.denominator)
    return F(total, scale), F(total + len(left), scale)


def test_channels():
    channels = 0
    policies = 0
    for q, k in [(2, 2), (2, 4), (3, 4), (3, 6), (100, 2)]:
        inputs = []
        full_set = list(tables(q, k))
        for table in full_set:
            if not (prod(exact_norm(q, a, b) for a, b in table) >= pair(q) ** (k // 2)):
                raise ArithmeticError(
                    "prod(exact_norm(q, a, b) for a, b in table) >= pair(q) ** (k // 2)"
                )
            laws = []
            for u in (F(21, 40), F(211, 400)):
                x = 1 - u / q
                laws.append(channel(q, table, (x, 1 - x)))
            (left, lwords, _), (right, rwords, _) = laws
            lo, hi = affinity(left, right)
            lo2, hi2 = affinity(lwords, rwords)
            if not (hi >= lo2):
                raise ArithmeticError("hi >= lo2")
            inputs.append((left, right, lo, hi))
            channels += 2
        if k == 4:
            # Enumerate every action at time 1 and every function mapping
            # the three reported outcomes to an action at time 2.
            h = min(data[2] for data in inputs)
            for first, *second in product(inputs, repeat=4):
                laws = []
                for j in (0, 1):
                    laws.append(
                        [first[j][i] * b for i, row in enumerate(second) for b in row[j]]
                    )
                a, b = affinity(*laws)
                if not (b >= h * h):
                    raise ArithmeticError("b >= h * h")
                policies += 1
    print("exact channel laws and 2-trial deterministic policies", channels, policies)


def interval_power(x, m, up):
    # Positive dyadic interval powers, directed rounding after each multiply.
    scale = 1 << 200
    error = scale - 1 if up else 0
    a = (x.numerator * scale + (x.denominator - 1 if up else 0)) // x.denominator
    result = scale
    while m:
        if m & 1:
            result = (result * a + error) // scale
        a = (a * a + error) // scale
        m //= 2
    return F(result, scale)


def inflation(q, j):
    # In either regime max G-G_*+E is between E at u_* and the
    # upper envelope of E within q^-6 of u_*. This interval also
    # contains the testing shifts 0.02/sqrt(k) to 0.06/sqrt(k) at k=L.
    p = 2 * q - j
    L = (2 * q) ** p
    if not (L > q**12):
        raise ArithmeticError("L > q**12")
    den = q**9
    m = isqrt((2 * q + 1) * den**2 // (2 * q - 1))
    zl = F(m, den) - 1
    zh = zl + F(1, den) + F(2, q**7)
    if not (zh * q < F(57, 100)):
        raise ArithmeticError("zh * q < F(57, 100)")
    if not (8 * F(21, 10 * q) ** p < F(1, q**12)):
        raise ArithmeticError("8 * F(21, 10 * q) ** p < F(1, q**12)")
    if not (F(57, 100 * q) ** p < F(1, 10**100 * q**2)):
        raise ArithmeticError("F(57, 100 * q) ** p < F(1, 10**100 * q**2)")

    def scaled_sum(z, upper):
        ratio = (1 + 2 * z) / (2 + z)
        factor = 1 + z * z * ratio**2 if j == 3 else ratio**2 + z**6
        return interval_power(2 * q * z, p, upper) * factor

    lo = scaled_sum(zl, False) / (2 * (1 + F(1, 10**100)))
    hi = scaled_sum(zh, True) / 2
    sqe = sum(F(1, 2**t * factorial(t)) for t in range(41))
    sqe_up = sqe + F(2, 2**41 * factorial(41))
    denom, coef = (2, F(-9, 16)) if j == 3 else (8, F(7, 16))
    lower = q * (lo * denom / sqe_up - 1)
    upper = q * (hi * denom / sqe - 1)
    if not (0 < lo <= hi < 1):
        raise ArithmeticError("0 < lo <= hi < 1")
    if not (coef - F(3, q) < lower <= upper < coef + F(3, q)):
        raise ArithmeticError("coef - F(3, q) < lower <= upper < coef + F(3, q)")
    if not ((upper - lower) < F(1, q**2)):
        raise ArithmeticError("(upper - lower) < F(1, q**2)")
    return lower, upper, L.bit_length()


def test_inflation():
    for q in (100, 127, 256, 512, 1024, 4096):
        sl, sh, sbits = inflation(q, 3)
        bl, bh, bbits = inflation(q, 5)
        print(
            "q, scaled 1/q coefficients S and B, bit lengths of L",
            q,
            float((sl + sh) / 2),
            float((bl + bh) / 2),
            sbits,
            bbits,
        )


def row_check(q):
    # Directly optimize each squared row modulus on the chosen side,
    # using the quadratic for the stationary condition. Evaluate
    # the two components and derivatives from the original logs.
    logd = (q - 2) * log1p(-2 / q) + 2 * log(2 / q)
    total = 0
    max_norm = max_deriv = 0
    for a in range(q + 1):
        for b in range(q - a + 1):
            if (a, b) in ((0, 0), (1, 1)):
                continue
            t = a + b
            zmax = (abs(a - b) + sqrt((a - b) ** 2 + 4 * q * (q - t))) / (2 * q)
            logM = 2 * ((q - t) * log(zmax) if q > t else 0)
            logM += 2 * max(a, b) * log1p(zmax)
            if min(a, b):
                logM += 2 * min(a, b) * log1p(-zmax)
            if not (logM >= min(a, b) * logd + abs(a - b) * log(4) - 1e-9):
                raise ArithmeticError("logM >= min(a, b) * logd + abs(a - b) * log(4) - 1e-9")
            if a == b:
                if not (logM >= a * logd + 2 * a * log(a) - 1e-9):
                    raise ArithmeticError("logM >= a * logd + 2 * a * log(a) - 1e-9")
            for u in (0.49, 0.5001, 0.56):
                x, y = 1 - u / q, u / q
                v = log(y / x * (2 + y / x)) - logd / 2
                vp = 1 / u - 1 / (2 * q - u) + 2 / (q - u)
                denom = logM + (2 * q + 1) * log(x) + t * v
                denom_p = -(2 * q + 1) / (q - u) + t * vp
                lx = (2 * (q - t) + 1) * log(x) + 2 * a * log(y) + 2 * b * log1p(x)
                ly = (2 * (q - t) + 1) * log(y) + 2 * a * log(x) + 2 * b * log1p(y)
                lx_p = -(2 * (q - t) + 1) / (q - u) + 2 * a / u - 2 * b / (2 * q - u)
                ly_p = (2 * (q - t) + 1) / u - 2 * a / (q - u) + 2 * b / (q + u)
                head = exp((lx - denom) / 2)
                tail = exp((ly - denom) / 2)
                head_p = head * (lx_p - denom_p) / 2
                tail_p = tail * (ly_p - denom_p) / 2
                # Inspect the log inequality even when the probability
                # itself is too small for double precision.
                if not (
                    ly - denom
                    <= log(2.24 / q) + max(-q / 2 * log(1.30), q * log(8.96 / q)) + 1e-9
                ):
                    raise ArithmeticError(
                        "ly - denom <= log(2.24 / q) + max(-q / 2 * log(1.30), q * log(8.96 / q)) + 1e-9"
                    )
                if not (abs(ly_p - denom_p) <= 8 * q):
                    raise ArithmeticError("abs(ly_p - denom_p) <= 8 * q")
                max_norm = max(max_norm, hypot(head, tail))
                max_deriv = max(max_deriv, hypot(head_p, tail_p))
                total += 1
    if not (max_norm < 0.9 and max_deriv < 4):
        raise ArithmeticError("max_norm < 0.9 and max_deriv < 4")
    print("q, other-row probes, largest norm and derivative", q, total, max_norm, max_deriv)


if __name__ == "__main__":
    test_channels()
    test_inflation()
    for q in (100, 127, 256):
        row_check(q)
