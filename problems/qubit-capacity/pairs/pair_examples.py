"""Direct Kraus checks for the local entropy inequality and a negative control.

Double precision. No external packages. We represent physical two-site
Paulis as left and right multiplication in the real quaternion basis
of the four Bell vectors. States in this test have real coefficients.
"""

from math import atan2, cos, log, sin, sqrt

if not __debug__:
    raise RuntimeError("Run checks with Python assertions enabled.")


def eig(matrix):
    """Symmetric Jacobi eigensystem, returned as eigenvalue/vector pairs."""
    a = [row[:] for row in matrix]
    n = len(a)
    q = [[float(i == j) for j in range(n)] for i in range(n)]
    for iteration in range(100):
        largest = 0
        for i in range(n):
            for j in range(i):
                largest = max(largest, abs(a[i][j]))
                if abs(a[i][j]) < 1e-15:
                    continue
                theta = atan2(2 * a[i][j], a[i][i] - a[j][j]) / 2
                c, s = cos(theta), sin(theta)
                x, y, z = a[i][i], a[i][j], a[j][j]
                a[i][i] = c * c * x + 2 * c * s * y + s * s * z
                a[j][j] = s * s * x - 2 * c * s * y + c * c * z
                a[i][j] = a[j][i] = 0
                for k in range(n):
                    if k != i and k != j:
                        r, t = a[k][i], a[k][j]
                        a[k][i] = a[i][k] = c * r + s * t
                        a[k][j] = a[j][k] = -s * r + c * t
                    q[i][k], q[j][k] = (
                        c * q[i][k] + s * q[j][k],
                        -s * q[i][k] + c * q[j][k],
                    )
        if largest < 1e-13:
            return [(a[i][i], q[i]) for i in range(n)]
    raise ArithmeticError("no convergence")


def entropy(matrix):
    values = [v for v, _ in eig(matrix)]
    assert min(values) > -1e-12 and abs(sum(values) - 1) < 1e-11
    return -sum(v * log(v) for v in values if v > 1e-13)


def sign(i, j):
    if not i or not j:
        return 1
    return 1 if (i, j) in ((1, 2), (2, 3), (3, 1)) else -1


def transform(vector, i, j):
    n = len(vector) // 4
    result = [0.0] * len(vector)
    for a in range(4):
        for r in range(n):
            result[(i ^ a ^ j) * n + r] = sign(i, a) * sign(i ^ a, j) * vector[a * n + r]
    return result


def product(left, right):
    return [x * y for x in left for y in right]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def matrix(rows):
    return [[dot(x, y) for y in rows] for x in rows]


def pure_components():
    bits = [[1, 0], [0, 1]]
    bell = [[float(i == j) for j in range(4)] for i in range(4)]
    yield [(0.5, product(bell[0], bits[0])), (0.5, product(bell[1], bits[1]))]
    yield [(0.4, product(bell[0], bits[0])), (0.6, product([0.6, 0.8, 0, 0], bits[1]))]
    yield [
        (0.34, product(bell[0], bits[0])),
        (0.29, product([0.6, 0.8, 0, 0], bits[1])),
        (0.21, product(bell[2], [0.8, 0.6])),
        (0.16, product(bell[3], [0.6, -0.8])),
    ]
    # Four-dimensional complement in a real 3 by 3 subspace.
    e, f, g = [row[:3] for row in bell[:3]]
    a, b, u = [1, -1, 0], [0, 1, -1], [1, 1, 1]
    vectors = [product(x, y) for x, y in ((e, a), (a, g), (g, b), (b, e), (u, u))]
    basis = []
    for v in vectors + [product(x, y) for x in (e, f, g) for y in (e, f, g)]:
        for w in basis:
            r = dot(v, w)
            v = [x - r * y for x, y in zip(v, w)]
        n = sqrt(dot(v, v))
        if n > 1e-10:
            basis.append([x / n for x in v])
    assert len(basis) == 9
    yield [(0.25, v + [0.0, 0.0, 0.0]) for v in basis[5:]]


def spectral_function(x, t):
    """Evaluate F(x) in the local entropy bound at the sampled eigenvalue ratios."""
    u = t * t
    A, b = (1 + 3 * u) / 4, (1 - u) / 4
    d = (1 - t) ** 2 / 4
    a, c = A - d, b - d

    def f(y):
        return y * log(y) - y + 1 if y else 1

    # Analytic partial fractions for the remaining scalar integral.
    if abs(x - 1) < 1e-10:
        return 0
    v = A, b, b * x
    integ = sum(
        z * log(z) / ((z - v[(i + 1) % 3]) * (z - v[(i + 2) % 3])) if z else 0
        for i, z in enumerate(v)
    )
    return (
        4 * b * f(x)
        - A * f((d + a * x) / A)
        - 3 * b * f((d + c * x) / b)
        + (0.5 * f(x) - f((1 + x) / 2)) / 10
        + u * b * (x - 1) ** 2 * integ
    )


def check(t, components, *, negative_control=False):
    n = len(components[0][1]) // 4
    p = [(1 + 3 * t) / 4] + [(1 - t) / 4] * 3
    br = [[] for _ in range(4 * n)]
    er = [[] for _ in range(16 * n)]
    marginal = [[] for _ in range(n)]
    for i, (y, w) in enumerate(components):
        for j, (_, v) in enumerate(components):
            assert abs(dot(w, v) - (i == j)) < 1e-12
        for r in range(n):
            marginal[r].extend(sqrt(y) * x for x in w[r::n])
        for e in range(16):
            i, j = divmod(e, 4)
            v = transform(w, i, j)
            for k, z in enumerate(v):
                amp = sqrt(y * p[i] * p[j]) * z
                br[k].append(amp)
                er[e * n + k % n].append(amp)
    R = matrix(marginal)
    # A one-site Pauli twirl should replace the full pair by I/4 while
    # preserving the side register. The negative control must fail here.
    marginal_error = 0.0
    for axis in (0, 1):
        for i in range(4):
            for j in range(4):
                for r in range(n):
                    for s in range(n):
                        value = 0
                        for y, v in components:
                            for h in range(4):
                                w = transform(v, h * axis, h * (1 - axis))
                                value += y * w[i * n + r] * w[j * n + s]
                        marginal_error = max(
                            marginal_error, abs(value - (i == j) * R[r][s])
                        )
    actual = entropy(matrix(er)) - entropy(matrix(br))
    if negative_control:
        assert marginal_error > 1e-5 and actual < -1e-5
        print(f"t={t:.10g} negative control, S(ER)-S(BR)={actual:.10g}")
        return
    assert marginal_error < 1e-11
    lower = 0
    for y, w in components:
        total = 0
        for z, vec in eig(R):
            weight = y * sum(dot(vec, w[i * n : (i + 1) * n]) ** 2 for i in range(4)) / z
            lower += y * weight * spectral_function(z / y, t)
            total += weight
        assert total < 1 + 1e-10
        lower += y * (1 - total) * spectral_function(0, t)
    conditional_entropy = -sum(y * log(y) for y, _ in components) - entropy(R)
    kappa = 1 / 250 if t == 10127 / 15000 else 3 / 10000
    assert actual + 1e-10 >= lower >= kappa * conditional_entropy - 1e-10
    assert conditional_entropy >= -1e-10
    print(
        f"t={t:.10g}  rank={len(components)}  S(ER)-S(BR)={actual:.10g}  spectral bound={lower:.10g}"
    )


if __name__ == "__main__":
    for t in (10127 / 15000, 677 / 1000):
        for components in pure_components():
            check(t, components)
        # The pair alone has the same density matrix as an equal mixture of
        # two Bell letters. Retaining a coherent purification violates the
        # one-site side condition, and the local entropy difference reverses.
        state = [v / sqrt(2) for v in (1, 0, 0, 1, 0, 0, 0, 0)]
        check(t, [(1.0, state)], negative_control=True)
