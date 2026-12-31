"""Checks for investigations/distant.md. Python 3.11+, standard library.

The rational calculations are exact. The Decimal interpolation is an example,
not the proof of the infinite paired construction or a Yang-Mills measurement.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import comb, factorial


def charge_checks():
    """Bound constants used in (2)--(6) and the angular induction."""
    assert F(2, 5) * 724 - 7 > 280
    assert 2 * 724**2 <= 2**20
    assert 4**2 * 3 <= 7**2
    assert F(4, 3) ** 2 <= 2  # 2^(l/2) >= 1+l/3 by Bernoulli
    q = F(1, 2**280)
    assert 4 * (2 * q / (1 - q) ** 2 + q / (1 - q)) < 1
    assert 512 * 2**80 * (32**2 + 1) < 2**100
    assert 2**100 * F(1, 2**108) < 32 * F(1, 2**12)
    assert 8 - 2 * 12 <= -12 and 2 * 12 <= 40
    bR = F(4, 2**32)
    assert 2 * bR + 2 * F(1, 2**15) + 512 * F(1, 2**22) < F(1, 4)
    assert 3 * 2 * 2**14 < 512**2
    assert F(27, 16) < 2  # maximum of 2u v-u^(4/3) over u>=0 is 27 v^4 /16


def maxwell_axis():
    """Exact free-reference pair in units of pi^-4, last coordinate is time."""
    def kronecker(i, j):
        return int(i == j)

    def hessian(a, b):
        # pi^2 times Hessian of 1/(4 pi^2 |x|^2) at the unit time vector.
        return F(-kronecker(a, b) + 4 * kronecker(a, 3) * kronecker(b, 3), 2)

    def curvature(i, j, k, l):
        return (
            hessian(i, l) * kronecker(k, j)
            - hessian(i, k) * kronecker(l, j)
            - hessian(j, l) * kronecker(k, i)
            + hessian(j, k) * kronecker(l, i)
        )

    for axis in range(3):
        mixed = sum(
            curvature(3, j, 3, k) * curvature(axis, j, axis, k)
            + curvature(3, j, axis, k) * curvature(axis, j, 3, k)
            for j in range(4)
            for k in range(4)
        )
        assert mixed == -2


def angular_witness():
    """Check the e^(8 i theta) witness at exact rational points and count weights."""
    def product(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def rotate_reflection(c, s, sign):
        # Householder reflection in (c,sign*s), applied to (1,sign*i).
        projection = (c, s)
        return (
            (1 - 2 * c * projection[0], -2 * c * projection[1]),
            (-2 * sign * s * projection[0], sign - 2 * sign * s * projection[1]),
        )

    for i in range(18):
        # 18 distinct test angles, compared in Gaussian rational arithmetic.
        c, s = F(1 - i * i, 1 + i * i), F(2 * i, 1 + i * i)
        z2 = product((c, s), (c, s))
        z4 = product(z2, z2)
        z8 = product(z4, z4)
        for sign in (-1, 1):
            first = rotate_reflection(c, s, 1)
            second = rotate_reflection(c, s, sign)
            assert second[0] == (-z2[0], -z2[1])
            assert second[1] == product(second[0], (0, -sign))
            # Cross-block entries of the square of the two-form.
            for u in range(2):
                for v in range(2):
                    b = product(first[u], second[v])
                    assert b == product(z4, product([(1, 0), (0, -1)][u],
                                                    [(1, 0), (0, -sign)][v]))
                    assert product(b, b) == product(z8, ((-1)**(u+v), 0))
    irreps = [(a, b) for a in range(11) for b in range(11)
              if (a + 1) * (b + 1) <= 11 and (a + b) % 2 == 0]
    candidates = [(a, b, c, d) for a, b in irreps for c, d in irreps
                  if a >= 4 and d >= 4 and (a+1)*(b+1) + (c+1)*(d+1) <= 11]
    assert candidates == [(4, 0, 0, 4)]


def chiral_wick():
    """Free axis triangle in units of pi^-6 with one color and Q=diag(1,-1,0)."""
    q = (1, -1, 0)

    def wick(legs):
        if not legs:
            return F(1)
        (a, chirality_a, axis_a), *rest = legs
        answer = F(0)
        for k, (b, chirality_b, axis_b) in enumerate(rest):
            if a == b or chirality_a == chirality_b or axis_a != axis_b:
                continue
            answer -= wick(rest[:k] + rest[k+1:]) / (b - a)**4
        return answer

    for left in (-1, 1):
        for middle in (-1, 1):
            value = sum(q[j] * q[k] * wick([(0, left, i)]*2
                        + [(1, middle, j)]*2 + [(2, 1, k), (2, -1, k)])
                        for i in range(3) for j in range(3) for k in range(3))
            assert value == (F(0) if left == middle else -F(1, 2))


def recurrence_checks():
    """Verify the polynomial and interpolation identities over the rationals."""
    for degree in range(1, 13):
        nodes = [2**k for k in range(2 * degree + 1)]
        coefficients = [1]
        for root in nodes:
            next_coefficients = [0] * (len(coefficients) + 1)
            for j, a in enumerate(coefficients):
                next_coefficients[j] -= root * a
                next_coefficients[j + 1] += a
            coefficients = next_coefficients
        assert coefficients[-1] == 1
        assert all(sum(c * root**j for j, c in enumerate(coefficients)) == 0
                   for root in nodes)
        x = F(13, 9)
        weights = []
        for node in nodes:
            w = F(1)
            for other in nodes:
                if other != node:
                    w *= (x - other) / (node - other)
            weights.append(w)
        for k in range(2 * degree + 1):
            assert sum(w * node**k for w, node in zip(weights, nodes)) == x**k
    # A badly conditioned left action cancels in the bilinear matrix ratio.
    def multiply(A, B):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]

    def inverse(A):
        a, b, c, d = A[0] + A[1]
        q = a*d - b*c
        assert q != 0
        return [[F(d, q), F(-b, q)], [F(-c, q), F(a, q)]]

    C = [[1, 10**150], [0, 1]]
    B = [[3, 1], [1, 5]]
    D = [[3 * 2**8, 2**9], [2**9, 5 * 2**10]]
    assert multiply(inverse(multiply(C, B)), multiply(C, D)) == multiply(inverse(B), D)


def positive_definite(matrix):
    """Sylvester test by fraction-free elimination with exact integer divisions."""
    a = [row[:] for row in matrix]
    old = 1
    for j in range(len(a)):
        pivot = a[j][j]
        if pivot <= 0:
            return False
        for k in range(j+1, len(a)):
            for l in range(k, len(a)):
                value, remainder = divmod(pivot*a[k][l] - a[k][j]*a[j][l], old)
                assert remainder == 0
                a[k][l] = a[l][k] = value
        old = pivot
    return True


def maxwell_threshold(n, q, bits=34):
    """Exact enclosure of R_n(q). A common diagonal congruence clears denominators."""
    a, b = q.numerator, q.denominator
    x, y, z = (b+a)*(b+2*a), b*(b+2*a), b*(b+a)
    pairs = [(factorial(k-1)*(x**k-y**k), factorial(k-1)*(y**k-z**k))
             for k in range(8, 2*n+9)]

    def above(r):
        p, s = r.numerator, r.denominator
        moments = [p*u - s*v for u,v in pairs]
        return positive_definite([moments[j:j+n+1] for j in range(n+1)])

    left, right = F(0), F(1)
    assert not above(left) and above(right)
    for _ in range(bits):
        middle = (left + right) / 2
        if above(middle):
            right = middle
        else:
            left = middle
    assert not above(left) and above(right)
    assert 1-left <= F(99, 2*n+11)*q
    # e^(-x) <= 1/(1+x) gives a rational consequence of the lower bound.
    assert 1-right >= q / (n + 1 + 2*q)
    if n == 0:
        exact = ((1+q)**-8 - (1+2*q)**-8) / (1 - (1+q)**-8)
        assert left <= exact < right
        if q == 1:
            assert exact == F(1261, 334611)
    return left, right


def threshold_checks():
    for q in (F(1), F(1, 16)):
        last = F(0)
        for n in (0, 1, 4, 8, 16):
            lower, upper = maxwell_threshold(n, q)
            assert last < lower
            last = upper
            print(f"D={n+4:2d}, q={q}, R_n in [{lower}, {upper}), "
                  f"approximately {float((lower+upper)/2):.8f}")
    for n in range(33):
        # Three-term recurrence energy for the trial in (27).
        num = sum((j+9) * comb(j+8,8) for j in range(n+1))
        den = sum((n+1-j)**2 * comb(j+8,8) for j in range(n+1))
        assert F(num, den) == F(99, 2*n + 11)
        # Radial oscillator conjugated by exp(-tE), polynomial coefficients.
        for t in (F(1), F(1,17)):
            p = [(-2*t)**k * comb(n+8,n-k) / factorial(k)
                 for k in range(n+1)] + [F(0)]
            for k in range(n+1):
                assert (8*t*k + 36*t)*p[k] - 4*(k+1)*(k+9)*p[k+1] == (8*t*n + 36*t)*p[k]


def bessel_bracket():
    """J8 divided by its positive leading coefficient, with alternating bounds."""
    def bounds(x):
        term = value = F(1)
        for j in range(1, 81):
            term *= -x*x/(4*j*(j+8))
            value += term
        assert x < 13 and term > 0
        return value - term*x*x/(4*81*89), value

    lower, upper = F(1222509226, 10**8), F(1222509227, 10**8)
    assert bounds(lower)[0] > 0 and bounds(upper)[1] < 0
    # No zero before sqrt(8^2-1/4), and consecutive zeros have spacing >= pi.
    assert F(7)**2 < F(255, 4) and F(7) + 2*3 > upper
    assert F(186816100, 10**7) < lower**2/8 and upper**2/8 < F(186816102, 10**7)
    print("j_8,1^2/8 strictly between 18.6816100 and 18.6816102")


def infrared_checks():
    critical = F(1261, 334611)
    p = 2**8 * critical / (1 + critical)
    q = 1 - p
    assert p == F(1261, 1312) and q == F(51, 1312)
    assert p + q * 3**8 == 2**8
    assert 2*p + 2*q/3 > F(19, 10)
    assert (1 + F(2, 100))**8 < 1 + F(20, 100)
    # The upper barrier is strict for all z>=100 by the binomial expansion.
    assert F(20) - 32*F(19, 10) < -32
    # Geometric recurrence budgets, one above-critical step in every triple.
    older = recent = F(1)
    for ratio in (F(2), F(1,8), F(1,8)):
        older, recent = recent, ratio * max(older, recent)
    assert max(older, recent) <= F(1, 4)

    # Beta integrals for the gapless spin-two tensor and trace improvement.
    def beta(k, r):
        total = F(1, r)
        for j in range(1, k):
            total *= j/(j+r)
        return total

    weight = lambda j: beta(j+2, F(5,2)) + F(2,3)*beta(j+1, F(5,2))
    assert weight(0) == F(8,21) and weight(1) == F(8,63)
    assert weight(0) * factorial(7) / 960 == 2
    assert 9*beta(3,F(3,2)) * factorial(7) / (144*16) == 3
    assert (F(1, 2**10) - F(1, 3**10)) / (1-F(1, 2**10)) < critical
    print("arithmetic triple weights and the gapless comparison coefficients checked exactly")


def euler_constant():
    """Euler--Maclaurin at n=256, through B90."""
    n = D(256)
    value = sum(1 / D(k) for k in range(1, 257)) - n.ln() - 1 / (2 * n)
    b = [F(1)]
    for i in range(1, 91):
        b.append(-sum(comb(i + 1, j) * b[j] for j in range(i)) / (i + 1))
        if i % 2 == 0:
            value += D(b[i].numerator) / (D(b[i].denominator) * i * n**i)
    assert str(value).startswith("0.57721566490153286060651209008240243104215933593992")
    return value


def shear(s, t, gamma):
    """Return L(t sqrt(s)) and the derivative in squared mass s, s>0."""
    x = t * s.sqrt()
    assert 0 < x < 32
    z = x * x / 4
    a = (x / 2).ln() + gamma
    i0, diff, hsum, hdiff, term, harmonic = map(D, (1, 0, 0, 0, 1, 0))
    for k in range(1, 401):
        term *= z / (k * k)
        harmonic += 1 / D(k)
        i0 += term
        diff += 2 * k * term
        hsum += harmonic * term
        hdiff += 2 * k * harmonic * term
        if term < D("1e-111"):
            break
    else:
        raise AssertionError("Bessel series did not converge")
    # z_n=x^n K_n(x).  The K0 series and the K1 derivative give z0,z1.
    z0 = hsum - a * i0
    z1 = i0 + a * diff - hdiff
    z2 = x * x * z0 + 2 * z1
    z3 = x * x * z1 + 4 * z2
    return (4 * z2 * z2 + z1 * z3) / 24, -(t * t) * (9 * z1 * z2 + z0 * z3) / 48


def row(s, gamma):
    """Three separated readings and the five moment coordinates through k=2."""
    if s == 0:
        return [D(1)] * 3 + [D(0)] * 5, None
    pairs = [shear(s, t, gamma) for t in (1, 2, 3)]
    ls = s.ln()
    for j in (1, 2):
        for l in range(j + 1):
            power = ls**l if l else D(1)
            lower = (ls ** (l - 1) if l > 1 else D(1)) * l
            pairs.append((s**j * power, s ** (j - 1) * (j * power + lower)))
    return [p[0] for p in pairs], [p[1] for p in pairs]


def linear_solve(columns, rhs):
    n = len(rhs)
    aug = [list(values) + [v] for values, v in zip(zip(*columns), rhs)]
    for j in range(n):
        k = max(range(j, n), key=lambda i: abs(aug[i][j]))
        aug[k], aug[j] = aug[j], aug[k]
        pivot = aug[j][j]
        assert pivot
        aug[j] = [v / pivot for v in aug[j]]
        for i in range(n):
            if i != j:
                mult = aug[i][j]
                aug[i] = [v - mult * a for v, a in zip(aug[i], aug[j])]
    return [r[-1] for r in aug]


def interpolation_check(precision):
    """Finite numerical illustration, independent of the limit proof."""
    with localcontext() as ctx:
        ctx.prec = precision
        gamma = euler_constant()
        delta = D(1) / 4
        copies = 10**6
        initial = [D(x) for x in ("0.16", "0.5", "1.1", "2.8", "5.5", "10", "21", "51")]
        target = row(delta**2, gamma)[0]
        for s in initial:
            target = [a + copies * b for a, b in zip(target, row(s, gamma)[0])]
        current = list(initial)
        for step in range(12):
            measured = row(D(0), gamma)[0]
            columns = []
            for s in current:
                vals, derivatives = row(s, gamma)
                measured = [a + copies * b for a, b in zip(measured, vals)]
                columns.append([copies * b for b in derivatives])
            residual = [a - b for a, b in zip(target, measured)]
            error = max(map(abs, residual))
            if error < D("1e-61"):
                break
            shift = linear_solve(columns, residual)
            current = [a + b for a, b in zip(current, shift)]
            assert min(current) > delta**2
        else:
            raise AssertionError("Newton iteration failed")
        r = (-delta).exp()
        test = r * measured[0] + measured[2] / 3**8 - (1 + r) * measured[1] / 2**8
        assert test > 0
        print(f"precision {precision}, Newton updates {step}, max residual {error:.3E}")
        print(f"three-time form at 1,2,3 in units (6 pi^4)^-1 = {test:.12g}")
        return [f"{v:.35f}" for v in current]


def late_negative():
    """Exact late sign for any such finite B with at most 8,000,000 massive fields."""
    t = 300
    r_upper = F(4, 5)  # exp(-1/4) < 4/5
    massless = r_upper + F(t, t + 2) ** 8 - (1 + r_upper) * F(t, t + 1) ** 8
    # For x>=75, L(x)<=x^3 e^(-2(x-1))<=75^3 2^(-148).
    upper = massless + 4 * 8_000_000 * F(75**3, 2**148)
    assert upper < -F(1, 250)
    print("late form at 300,301,302 times 6 pi^4 300^8 is below -1/250")


if __name__ == "__main__":
    charge_checks()
    maxwell_axis()
    angular_witness()
    chiral_wick()
    recurrence_checks()
    print("angular induction, Maxwell pair, rotation and recurrence witnesses checked exactly")
    threshold_checks()
    bessel_bracket()
    infrared_checks()
    first = interpolation_check(100)
    second = interpolation_check(120)
    assert first == second
    print("shifted squared masses verified to 35 printed decimal places")
    print(*second, sep="\n")
    late_negative()
