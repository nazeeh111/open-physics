"""Check the Gaussian sweep and time-transfer calibration in gaussian-sweep.md."""

from cmath import exp as cexp
from itertools import product
from math import asinh, cos, cosh, exp, isclose, log, pi, prod, sqrt


def check_colors(shape, mass, spacing):
    axes = [range(n) for n in shape]
    sites = list(product(*axes))
    odd = [x for x in sites if sum(x) % 2]
    even = [x for x in sites if not sum(x) % 2]
    indices = {x: i for i, x in enumerate(odd)}
    # Store B sparsely as the column indices of nonzero entries in each row.
    rows = []
    for x in even:
        row = []
        for j, n in enumerate(shape):
            for step in (-1, 1):
                y = list(x)
                y[j] = (y[j] + step) % n
                row.append(indices[tuple(y)])
        rows.append(row)
    s = 2 * len(shape) + (mass * spacing) ** 2
    observed = []
    for frequencies in product(*axes):
        angles = [2 * pi * k / n for k, n in zip(frequencies, shape)]
        mode = [cexp(1j * sum(a * j for a, j in zip(angles, x))) for x in odd]
        even_values = [sum(mode[j] for j in row) for row in rows]
        twice = [0j] * len(odd)
        for val, row in zip(even_values, rows):
            for j in row:
                twice[j] += val
        eigenvalue = (2 * sum(cos(a) for a in angles)) ** 2
        assert max(abs(v - eigenvalue * z) for v, z in zip(twice, mode)) < 1e-9
        observed.append(sum(abs(v) ** 2 for v in even_values) / len(odd) / s**2)
    assert prod(shape) == 2 * len(odd)
    rho = max(observed)
    assert isclose(rho, (2 * len(shape) / s) ** 2, rel_tol=1e-13)
    return rho


def physical_threshold(dim, rho, a):
    return 2 * asinh(sqrt(dim * (1 / sqrt(rho) - 1) / 2)) / a


if __name__ == "__main__":
    for shape in [(6,), (4, 6), (4, 4, 4), (4, 4, 4, 4)]:
        rho = check_colors(shape, mass=1.7, spacing=0.4)
        energy = physical_threshold(len(shape), rho, 0.4)
        assert isclose(2 * cosh(0.4 * energy), 2 + (1.7 * 0.4) ** 2)
        print(f"shape={shape}, centered sweep norm squared={rho:.9f}, E={energy:.9f}")
    d, m = 4, 1.7
    print("a       (1-rho)/a^2   physical E    -log(rho)/a")
    for a in (0.5, 0.25, 0.125, 0.0625, 0.03125):
        rho = (2 * d / (2 * d + (m * a) ** 2)) ** 2
        energy = physical_threshold(d, rho, a)
        ratio = exp(-a * energy)
        assert isclose(ratio + 1 / ratio, 2 + (m * a) ** 2, rel_tol=1e-12)
        print(f"{a:.5f} {((1-rho)/a**2):12.8f} {energy:12.8f} {-log(rho)/a:12.8f}")
    assert abs((1 - rho) / a**2 - m**2 / d) < 0.001
