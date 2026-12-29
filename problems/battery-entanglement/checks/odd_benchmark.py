"""Integer certificates for the all-size commuting benchmark.

Run with python3 -OB odd_benchmark.py. Uses only the standard library.
The accompanying manuscript gives the analytical argument and reduction.
"""

from fractions import Fraction
from math import comb, factorial


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def quartic_moment():
    # Integrate a finite Taylor polynomial on [0, 3]. The signed difference
    # of the two integrands for the true integral is positive beyond 3.
    def integrate(power, order):
        return sum(
            (-1) ** j
            * Fraction(
                3 ** (4 * j + power + 1),
                12**j * factorial(j) * (4 * j + power + 1),
            )
            for j in range(order + 1)
        )

    margin = integrate(2, 31) - Fraction(7, 6) * integrate(0, 32)
    require(margin > Fraction(6, 1000), "quartic second moment lower bound")


def middle_sizes(m):
    # At beta=m/(m+2) the exponent for this term is a/b < 84.
    # Scale by 129! b^129. The neglected tail is at most twice term 129
    # since the ratio to the next term is always below 2/3.
    b = 4 * (m + 2)
    lower_num = upper_den = 0
    for j in range(m // 2 + 1):
        a = (m - 4 * j) ** 2
        require(3 * a < 2 * 130 * b, ("tail", m, j))
        v = p = 1
        for k in range(1, 130):
            v *= a
            p = k * b * p + v
        count = comb(m // 2, j)
        lower_num += a * count * p
        upper_den += count * (p + 2 * v)
    require(lower_num**2 > 2 * m**3 * upper_den**2, ("middle bracket", m))


def phase_polynomial(m, h):
    # h of m transposed signs are negative. Terms with the same square are
    # collected by the smaller count of signs in the Gaussian expansion.
    output = [0] * (m // 2 + 1)
    for a in range(m - h + 1):
        for b in range(h + 1):
            residue = (m - 2 * h - 2 * a + 2 * b) % 8
            sign = 1 if residue in (1, 7) else -1
            output[min(a + b, m - a - b)] += sign * comb(m - h, a) * comb(h, b)
    return output


def basis(m, extra, degree, j):
    # Coefficients of (m+(m+extra)t)^j (m+mt)^(degree-j) follow by
    # differentiating and clearing the two linear denominators.
    previous, current = 0, m**degree
    yield current
    for k in range(degree):
        numerator = (m * (degree - 2 * k) + extra * (j - k)) * current
        numerator += (m + extra) * (degree - k + 1) * previous
        value, residual = divmod(numerator, m * (k + 1))
        require(residual == 0, ("integrality", m, j, k))
        previous, current = current, value
        yield value
    require(current == (m + extra) ** j * m ** (degree - j), ("right endpoint", m, j))


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def small_sizes(m):
    # Map t>=0 to the interval 1 <= x <= 1+extra/m, where x=e^(8 lambda/m^2).
    extra = {3: 9, 5: 4}.get(m, 3)
    degree = (m * m - 1) // 8
    powers = [((m - 2 * i) ** 2 - 1) // 8 for i in range(m // 2 + 1)]
    columns = list(zip(*(basis(m, extra, degree, j) for j in powers), strict=True))
    paired = phase_polynomial(m, m // 2)
    walk = [0] * len(powers)
    for j in range(m // 2 + 1):
        walk[min(2 * j, m - 2 * j)] += 2 * comb(m // 2, j)
    require(paired == walk, ("one excess sign versus fair walk", m))
    numerator = dot([p * (8 * j + 1) for p, j in zip(paired, powers)], columns[-1])
    denominator = dot(paired, columns[-1])
    require(numerator**2 > 2 * m**3 * denominator**2, ("small bracket", m))
    ref = [dot(paired, col) for col in columns]
    for h in range(m // 2):
        other = phase_polynomial(m, h)
        for k, col in enumerate(columns):
            require(abs(dot(other, col)) <= ref[k], ("coefficient", m, h, k))
    return (degree + 1) * (m // 2)


if __name__ == "__main__":
    quartic_moment()
    for m in range(73, 336, 2):
        middle_sizes(m)
    print("Quartic moment and odd m from 73 through 335 passed.", flush=True)
    count = sum(small_sizes(m) for m in range(3, 72, 2))
    print(f"Odd m from 3 through 71 passed {count} absolute coefficient inequalities.")
