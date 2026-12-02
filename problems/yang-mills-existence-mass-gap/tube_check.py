"""Numerical cross-checks for tube.md, using the Python standard library."""

from math import cos, exp, fsum, pi, sin, sqrt


def bessel_ratios(beta, modes, points):
    """Midpoint quadrature for I_k/I_1. Removing exp(beta) prevents overflow."""
    angles = [pi * (i + 0.5) / points for i in range(points)]
    weights = [exp(beta * (cos(t) - 1)) for t in angles]
    coeffs = [fsum(w * cos(k * t) for w, t in zip(weights, angles))
              for k in range(1, modes + 1)]
    return [c / coeffs[0] for c in coeffs]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def row_ratio(beta, nodes, modes):
    """Dirichlet sine discretization of the radial class-function operator."""
    angles = [pi * (i + 1) / (nodes + 1) for i in range(nodes)]
    scale = sqrt(2 / (nodes + 1))
    basis = [[scale * sin(k * t) for t in angles] for k in range(1, modes + 1)]
    transpose = list(zip(*basis))
    potential = [exp(-beta * (1 - cos(t)) / 2) for t in angles]
    kinetic = [x ** 4 for x in bessel_ratios(beta, modes, 1100)]

    def apply(vec):
        weighted = [p * v for p, v in zip(potential, vec)]
        coeffs = [c * dot(row, weighted) for c, row in zip(kinetic, basis)]
        return [p * dot(row, coeffs) for p, row in zip(potential, transpose)]

    vectors = basis[:2]
    for _ in range(18):
        orthogonal = []
        for v in vectors:
            w = apply(v)
            if orthogonal:
                first = orthogonal[0]
                overlap = dot(w, first)
                w = [a - overlap * b for a, b in zip(w, first)]
            norm = sqrt(dot(w, w))
            orthogonal.append([a / norm for a in w])
        vectors = orthogonal
    eig = [dot(v, apply(v)) for v in vectors]
    return eig[1] / eig[0]


if __name__ == "__main__":
    limit = (3 - sqrt(8)) ** 2
    errors = []
    print("beta  tube ratio  grid difference  strip E[trace/2], area=beta")
    for beta in (8, 32, 128, 512):
        fine = row_ratio(beta, 200, 120)
        coarse = row_ratio(beta, 170, 100)
        factor = bessel_ratios(beta, 2, 1100)[1]
        print(f"{beta:4d}  {fine:.8f}  {abs(fine-coarse):.2e}         {factor**beta:.8f}")
        assert abs(fine - coarse) < 1e-6
        errors.append(abs(fine - limit))
    assert all(y < x for x, y in zip(errors, errors[1:]))
    assert errors[-1] < 0.00006
    print(f"Predicted limits: tube {limit:.8f}, strip {exp(-1.5):.8f}")
