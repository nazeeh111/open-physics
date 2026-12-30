"""A full common polynomial for the pair 2, 2 + 10^(-6), Section 7.3.

A list c of length n+1 and an integer q represent the polynomial A via
   q (1+t)^n A((t-1)/(t+1)) = sum_j c[j] t^j.
Positive coefficients certify positivity on the complete interval
after checking both endpoints. Construction uses the Chebyshev recurrence.
The global verifier only needs the resulting coefficient lists.
"""

from fractions import Fraction as F
from math import comb, isqrt, lcm


def need(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def scale(s, v):
    return [s * x for x in v]


def add(u, v):
    return [x + y for x, y in zip(u, v, strict=True)]


def mul(u, v):
    a = [0] * (len(u) + len(v) - 1)
    for j, x in enumerate(u):
        if x:
            for k, y in enumerate(v):
                a[j + k] += x * y
    return a


def power(u, n):
    if n == 0:
        return [1]
    half = power(u, n // 2)
    result = mul(half, half)
    return mul(result, u) if n % 2 else result


P = [1, 1]


def peak(i):
    # The variable x-i equals 2t/(1+t) at i=-1 or -2/(1+t) at i=1.
    # Therefore cos(theta) = C/S with S = 2(1+t)^2 and S-C = t^2 or 1.
    S = scale(2, power(P, 2))
    C = add(S, [-int(i == 1), 0, -int(i == -1)])
    v, w = [1], C
    kernels = {}
    for d in range(2, 13):
        v, w = w, add(scale(2, mul(C, w)), scale(-1, mul(power(S, 2), v)))
        if d >= 11:
            # w = S^d T_d(C/S). Divide S^d-w by the monomial S-C.
            gap = add(power(S, d), scale(-1, w))
            missing = gap[:2] if i == -1 else gap[-2:]
            need(missing == [0, 0], "exact kernel division")
            kernels[d] = gap[2:] if i == -1 else gap[:-2]
    numerator = add(scale(144, mul(S, kernels[11])), scale(121, kernels[12]))
    denominator = 2**12 * (11 * 12) ** 2
    need(numerator[0 if i == -1 else -1] == denominator, "unit peak")
    return power(numerator, 10), denominator**10


def construct(z):
    # The tests are -1 and 1, m=1, Delta=1/2. Round downward so
    # the relative height at x=-1 is at least the one at x=1.
    scale2 = 1 << 80
    left = isqrt(scale2**2 // (z + 1))
    right = isqrt((left**2 * (z + 1)) // (z - 1))
    slopes = {i: (F(1) / (2 * (z - i)) - i) / 2 for i in (-1, 1)}
    d = lcm(*(s.denominator for s in slopes.values()))
    total = [0] * 225
    for i, c in ((-1, left), (1, right)):
        shift = [-1 - i, 1 - i]
        a = int(d * slopes[i])
        quadratic = add(
            power(add(scale(d, P), scale(a, shift)), 2), scale(d * d, power(shift, 2))
        )
        lagrange = [1, 0, 0] if i == -1 else [0, 0, 1]
        kernel, den = peak(i)
        total = add(total, scale(c, mul(quadratic, mul(lagrange, kernel))))
    return total, den * d * d * scale2


def verify(z, coeff, q):
    need(len(coeff) == 225 and q > 0, "degree data")
    # At t=-1 the substitution tests the degree-224 leading term.
    need(sum((-1) ** j * x for j, x in enumerate(coeff)) > 0, "exact degree")
    # On 0 <= t <= 1, use t=u/(1+u), multiply by (1+u)^224.
    # On 1 <= t use t=1+u. In both cases u is nonnegative.
    left = [0] * 225
    right = [0] * 225
    for j in range(225):
        left[j] = sum(coeff[i] * comb(224 - i, j - i) for i in range(j + 1))
        right[j] = sum(coeff[i] * comb(i, j) for i in range(j, 225))
    need(min(left) > 0 and min(right) > 0, "strict positivity on both halves")
    # A(x)^2 (z-x) reaches its maximum at x=-1, by 450 exact signs.
    upper = scale((z + 1) * coeff[0] ** 2, power(P, 449))
    values = mul([z + 1, z - 1], power(coeff, 2))
    gap = add(upper, scale(-1, values))
    need(len(gap) == 450 and min(gap) >= 0 and gap[0] == 0, "global maximum")
    hminus, hplus = F(coeff[0], q), F(coeff[-1], q)
    need(
        (1 - F(1, 2**70)) ** 2 <= (z - 1) * hplus**2 <= (z + 1) * hminus**2 <= 1, "test heights"
    )
    return hminus, hplus


def main():
    eta = F(1, 10**6)
    a, b = F(2), 2 + eta
    left = verify(a, *construct(a))
    right = verify(b, *construct(b))
    # B is the product of the degree-224 polynomials. B^2 Q has
    # its largest modulus at -1. Test B(x)(x-a) at -1 and B(x)(x-b) at 1.
    ratio = (left[1] * right[1] * (b - 1)) / (left[0] * right[0] * (b + 1))
    need(ratio * (1 - F(33, 100) * eta) > 1, "prescribed split")
    print("Degree 448 for B. Both degree-449 free factors peak at -1.")
    print("Checked 900 global inequalities and positivity on both halves.")
    print("With B prescribed on each side the log cost exceeds 0.33 eta.")


if __name__ == "__main__":
    main()
