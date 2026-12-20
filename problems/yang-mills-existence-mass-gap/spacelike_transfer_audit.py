"""Independent finite checks for the spacelike-transfer argument.

Run with python3 -ISB spacelike_transfer_audit.py.
Uses the Python standard library. No generated files or network calls.
"""

import itertools
import json
import math
from fractions import Fraction as F
def require(condition, message):
    if not condition:
        raise AssertionError(message)


def mod_rank(rows, width):
    """A full-rank minor mod a prime certifies full rank over the rationals."""
    prime = 1_000_003
    require(all(prime % n for n in range(2, math.isqrt(prime) + 1)), "modulus is composite")
    basis = {}
    for row in rows:
        require(len(row) == width, "wrong matrix width")
        v = [(x.numerator * pow(x.denominator, -1, prime)) % prime for x in row]
        for i, entry in enumerate(v):
            if entry == 0:
                continue
            if i not in basis:
                inv = pow(entry, -1, prime)
                basis[i] = [a * inv % prime for a in v]
                break
            u = basis[i]
            for j in range(i, width):
                v[j] = (v[j] - entry * u[j]) % prime
        if len(basis) == width:
            break
    return len(basis)


def null_points():
    """Rational directions inside a single small positive-3 cap with E>3."""
    for i, j in itertools.product(range(-3, 4), repeat=2):
        t, u = F(i, 17), F(j, 17)
        d = 1 + t * t + u * u
        n = (2 * t / d, 2 * u / d, (2 - d) / d)
        require(sum(a * a for a in n) == 1 and n[2] > F(4, 5), "invalid cap")
        for e in map(F, (4, 5, 6, 7)):
            yield (e, *(e * a for a in n))


def powers(u, degree):
    return [math.prod((u[j] for j in js), start=F(1))
            for k in range(degree + 1)
            for js in itertools.combinations_with_replacement(range(len(u)), k)]


def interpolation():
    def row(point):
        e, *u = point
        return [x / (2 * e) for x in powers(u, 3)] + [x / 2 for x in powers(u, 2)]

    rank3 = mod_rank((row(k) for k in null_points()), 30)
    rank1 = mod_rank((row((F(e), F(e))) for e in range(4, 21)), 7)
    require(rank3 == 30 and rank1 == 4, "spatial interpolation check failed")
    return {"degree_P_Q": [3, 2], "cap_rank_of_30": rank3, "one_ray_rank_of_7": rank1}


def polarization():
    labels = list(itertools.combinations_with_replacement(range(4), 2))
    width = 5 * len(labels)

    def constraint(k, weights):
        row = [F(0)] * width
        for i, j, scale in weights:
            start = 5 * labels.index(tuple(sorted((i, j))))
            for a, b in enumerate((1, *k)):
                row[start + a] += scale * b
        return row

    def rank_one_rows():
        for k in null_points():
            cov = (k[0], *(-x for x in k[1:]))
            for i, j in labels[1:]:
                yield constraint(k, [(i, j, 1), (0, 0, -cov[i] * cov[j] / k[0] ** 2)])

    def conservation_rows():
        for k in null_points():
            for j in range(4):
                yield constraint(k, [(i, j, k[i]) for i in range(4)])

    affine_rank = mod_rank(rank_one_rows(), width)
    ward_rank = mod_rank(conservation_rows(), width)
    require((affine_rank, ward_rank) == (50, 46), "wrong affine rank")
    # Four independent solutions c of conservation alone witness nullity at least
    # four over Q. The modular rank then forces equality over Q as well.
    for k in null_points():
        cov = (k[0], *(-x for x in k[1:]))
        for a in range(4):
            def tensor(i, j):
                metric = int(i == j) * (1 if i == 0 else -1)
                return cov[i] * (j == a) + cov[j] * (i == a) - metric * k[a]

            for j in range(4):
                require(sum(k[i] * tensor(i, j) for i in range(4)) == 0, "divergence")
            if a == 1:
                require(tensor(0, 1) == k[0], "lost linear null charge")
    return {"affine_unknowns": width, "pure_null_rank": affine_rank,
            "conservation_rank": ward_rank, "conserved_affine_modes": width - ward_rank}


def sheet_signs():
    # Divide the jump of 1/(s-m²) by -2πi. Its scalar k0 residues
    # are +1/(2E) and -1/(2E). Multiplication by k0 gives the charge case.
    for e in (F(1, 100), F(1), F(127, 13)):
        weights = [sign / (2 * e) for sign in (1, -1)]
        require(sum(weights) == 0, "scalar initial value")
        require(sum(x * y for x, y in zip(weights, (e, -e))) == 1, "charge initial value")
        require(sum(abs(x) for x in weights) != 0, "same-sign negative control")
        require(sum(x * y for x, y in zip(map(abs, weights), (e, -e))) == 0,
                "wrong-sign charge control")
    # In a radius-r cone cap, suppress angular constants and both sheet factors.
    # Linear k0 gives ∫u² du, pure null k0*k_j gives ∫u³ du.
    for r in (F(1, 2), F(1, 128), F(1, 65536)):
        require((r ** 3 / 3) / r ** 3 == F(1, 3), "linear scaling")
        require((r ** 4 / 4) / r ** 3 == r / 4, "quadratic scaling")
    return {"scalar_initial_value": 0, "linear_charge_initial_value": 1,
            "wrong_sheet_charge": 0, "variation_orders": [3, 4]}


def complex_rapidity():
    # Stable light-front coordinates for Im[i λ(cosh z,sinh z)].
    # x can be huge. The depth would be lost by naive subtraction of
    # two very large and nearly equal hyperbolic functions.
    checked = 0
    for x, y, j in itertools.product(
        (-500, -50, -0.25, 0, 0.25, 50, 500),
        (0, 0.9, math.pi / 2 - 1e-12, math.pi / 2 + 1e-11, math.pi, 4.6),
        range(16),
    ):
        c, s = math.cos(y), math.sin(y)
        theta = j * math.pi / 8
        a = 1 + abs(c) * math.cos(theta) / 4
        b = abs(c) * math.sin(theta) / 4
        u = math.exp(x) * (a * c - b * s)
        v = math.exp(-x) * (a * c + b * s)
        margin = abs(c) * math.exp(-abs(x)) / 2
        require(u * c > 0 and v * c > 0 and min(abs(u), abs(v)) >= margin * 0.999999,
                "lambda disk left its tube")
        checked += 1
    y = math.pi / 2 - 1e-9
    require((math.cos(y) - math.sin(y) / 4) * (math.cos(y) + math.sin(y) / 4) < 0,
            "constant radius should fail near seam")
    return {"scaled_disk_cases": checked, "constant_disk_leaves_tube": True}


def oriented_pairs():
    # Rational invariants are exact. Store spatial lengths squared so no
    # square root or cancellation enters the check. u and n are orthogonal.
    checked = 0
    for m, size, excess in itertools.product((F(0), F(1, 7), F(4)),
                                             (F(1, 101), F(1), F(50)),
                                             (F(0), F(5), F(10 ** 10))):
        e, ceiling = m + 1, m + 1 + F(1, 1000)
        delta = min(size ** 2 * (1 - e / ceiling), e ** 2 - m ** 2) / 2
        for mass2 in (m ** 2, m ** 2 + delta):
            other2 = m ** 2 + excess
            t = (other2 - mass2 + size ** 2) / (2 * e)
            r2, w2 = e ** 2 - mass2, t ** 2 + size ** 2
            require(t > size ** 2 / (2 * ceiling) and r2 > 0 and w2 > 0,
                    "transfer tail or oriented geometry failed")
            require((e + t) ** 2 - r2 - w2 == other2, "wrong final shell")
            require((mass2 + other2 + size ** 2) ** 2 > 4 * mass2 * other2,
                    "degenerate Lorentz orbit")
            checked += 1
    # If the selected initial mass is far above the bottom, orthogonal
    # geometry can reverse the energy ordering.
    require((0 - 9 + 1) / 8 < 0, "initial mass restriction matters")
    return {"oriented_orbits": checked, "unrestricted_mass_can_reverse_order": True}


def main():
    result = [check() for check in (interpolation, polarization, sheet_signs,
                                     complex_rapidity, oriented_pairs)]
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
