"""Exact analytic bounds used outside and between the finite grid points."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial

from row_estimate import COEFF, COIN, N, estimate, response, rule
from row_mass import C, f, require, strip
from row_upper import GRID, MARGIN, OUT, STEP


def certify_derivatives():
    # Bound |f'| on [0.974,1], |f''| on [0.974,0.991],
    # and sqrt(x(1-x)) |f'(x)| on [0.879,0.976].
    # Each quantity in a factor is monotone except for signed factors,
    # whose absolute values are bounded at the two endpoints.
    b = 100_000
    z = b**2
    den = C.denominator * b**131
    squared = den**2
    for a in range(87900, b):
        v = a + 1
        left = a * a
        right = v * v
        rem = z - left
        g = max(abs(124 * z - 132 * left), abs(124 * z - 132 * right))
        k = max(abs(123 * z - 129 * left), abs(123 * z - 129 * right))
        u = C.numerator * v**123 * rem**3 * g
        if a < 97600:
            require(a * (b - a) * u**2 < 33 * z * squared, ("weighted slope", a))
        if a >= 97400:
            require(u < 54 * den, ("slope", a))
        if a >= 97400 and a < 99100:
            # Signed inner quadratic (123 -129t)(124 -132t) -264t(1-t).
            # Monotone on this short interval of t=x*x.
            require(
                2 * (129 * 132 + 264) * left > (123 * 132 + 129 * 124 + 264) * z, "quadratic"
            )
            h = max(
                abs((123 * z - 129 * j) * (124 * z - 132 * j) - 264 * j * (z - j))
                for j in (left, right)
            )
            d2 = C.numerator * v**122 * rem**2 * h
            require(d2 * b < 8000 * den, ("curvature", a))
            require(k * g + 264 * right * rem >= h, "triangle")
    print("Derivative intervals", b - 87900)


def check_outside():
    e = Q(1, 100)
    tail = f(Q(12, 100)) / Q(12, 100)
    require(tail < Q(1, 10**80), "small eigenvalues")
    require(f(Q(88, 100)) / Q(88, 100) < e, "small target")
    require(f(Q(9, 10)) < e and Q(899, 1000) + Q(1, N) < Q(9, 10), "small score")
    # e^x > x^4/24 for the union bound
    far = 2 * N * Q(19, 1000) ** 2
    require((N + 1) * 24 / far**4 < Q(1, 20), "distant cut")
    for x in (Q(879, 1000), Q(975, 1000)):
        require(x * (1 - x) >= Q(155, 1000) ** 2, "left sigma")
    require(Q(88, 100) * Q(12, 100) < Q(325, 1000) ** 2, "left max sigma")
    a, b = Q(162, 100000), Q(18, 100000)
    require(a * Q(325, 1000) < Q(6, 10000), "left support")
    require(f(Q(9756, 10000)) > Q(79, 100), "left identity")
    require(f(Q(9898, 10000)) < Q(21, 100), "right identity")
    require(33 * a * a < (e - tail) ** 2 * (1 - a / Q(155, 1000)), "angular difference")
    require(54 * b + tail < e, "right difference")
    require(
        N * (a - Q(5, N) / Q(155, 1000)) ** 2 > 4 * (1 + a / Q(155, 1000)), "left deviation"
    )
    require(N * (b - Q(5, N)) ** 2 > 4 * (Q(1, 100) + b), "right deviation")
    g = Q(3988, 10000)
    require(g * g * 44 < 7, "normal constant")
    integral = sum(Q((-1) ** i * 2 ** (i + 1), factorial(i) * (2 * i + 1)) for i in range(12))
    require(Q(1, 2) - g * integral < Q(23, 1000), "normal tail")
    require(Q(46, 1000) + Q(12, 88) ** 4 < Q(1, 20), "union")
    print("Outer regimes checked")


def interpolation():
    p = [Q(abs(c), 10**6) for c in COEFF]
    u, du, ddu = sum(p), sum(i * c for i, c in enumerate(p)), 2 * p[2] + 6 * p[3]
    r = Q(29, 100)
    require(du + 16 * u < r / 4, "response slope")
    require(ddu + 32 * du + 240 * u < 20 * r * r, "response curvature")
    require(20 * 54**2 + Q(5, 4) * 8000 < 70000, "score curvature")
    require(Q(974, 1000) ** 2 > Q(31, 33), "descending branch")
    require((N - 2) * Q(99, 10000) > 16000, "dispersion")
    step = Q(STEP, GRID)
    err = (8000 + 70000 * Q(6, 5) ** 2) * step**2 / (8 * N**2)
    require(
        err + Q(68, N * COIN) + Q(1, 10**80) + Q(1, OUT) < Q(MARGIN, OUT), "tolerance charge"
    )
    require(126**2 < 16000, "square root")
    # Fourier bounds with 3/pi > 0.95 and pi > 3.14.
    g = Q(95, 100)
    require(Q(21, 22) > g and 1 / (Q(314, 100) * g**2) < Q(39, 100), "Fourier 1")
    require(1 / (2 * Q(314, 100) * g**6) < Q(49, 100) ** 2, "Fourier 2")
    require(4 * factorial(3) * 2**3 * 100 < 16000 * 126, "Fourier remainder")
    print("Curvature, smoothing and rounding checked")


def examples():
    for n in range(2, 25):
        for a in (1, 3, 5):
            p = Q(a, 7)
            start, l, h, tot, top, rest = strip(n, a, 7, n - 1)
            masses = [comb(n, j) * p**j * (1 - p) ** (n - j) for j in range(n + 1)]
            require(rest >= 0, "omission")
            for i in range(len(l)):
                require(Q(l[i], top) <= masses[start + i] <= Q(h[i], tot), "strip")
    for n in range(2, 12):
        row = [[0] * (n + 1) for _ in range(n + 1)]
        for word in product((0, 1), repeat=n):
            j = word.count(0)
            length = max(word[:i].count(0) + word[i:].count(1) for i in range(n + 1))
            for r in range(j + 1, length + 1):
                row[j][r] += 1
        require(
            all(row[j][r] <= comb(n, r) for j in range(n + 1) for r in range(j + 1, n + 1)),
            "reflection",
        )
    for j in (1, N // 2, N - 1, N, 1663800):
        v = estimate(j, 0, COIN - 1)
        require(v == rule(Q(j, N)), "coin coupling")
    require(response(Q(1, 2)) == Q(500026, 10**6), "example at one half")
    for trip in ((-1, 0, 0), (N + 1, 0, 1), (N, COIN, 0), (N, 0, -1), (N, True, 1)):
        try:
            estimate(*trip)
        except ValueError:
            continue
        raise ValueError(("accepted", trip))
    print("Small binomial, reflection and readout checks passed")


if __name__ == "__main__":
    examples()
    interpolation()
    check_outside()
    certify_derivatives()
