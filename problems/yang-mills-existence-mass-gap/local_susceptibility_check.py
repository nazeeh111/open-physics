"""Exact wall-residual and susceptibility checks on a four-site periodic grid.

The Z2 Wilson model has one plaquette with tanh(b)=1/2, all other
couplings zero. Product-Haar character orthogonality integrates all links
exactly. No Monte Carlo data or third-party packages are used.
"""

from fractions import Fraction
from itertools import product


SIDE = 4
SITES = tuple(product(range(SIDE), repeat=3))
EDGES = [(site, direction) for site in SITES for direction in range(3)]
BITS = {edge: 1 << i for i, edge in enumerate(EDGES)}


def step(site, direction):
    result = list(site)
    result[direction] = (result[direction] + 1) % SIDE
    return tuple(result)


def boundary(site):
    return (BITS[site, 0] | BITS[site, 1] |
            BITS[step(site, 0), 1] | BITS[step(site, 1), 0])


def on_wall(site, shift):
    return any(x == y for x, y in zip(site, shift))


def wall_edges(shift):
    return sum(BITS[site, axis] for site, axis in EDGES
               if on_wall(site, shift) or on_wall(step(site, axis), shift))


def expectation_with_density(coefficients, weighted, tilt):
    """Return integral of the square polynomial against 1+t*chi_weighted."""
    return sum(value * (value + tilt * coefficients.get(mask ^ weighted, 0))
               for mask, value in coefficients.items())


def residual_ratio(fourier_sign=False):
    weighted = boundary((0, 0, 0))
    tilt = Fraction(1, 2)
    volume = len(SITES)
    coefficients = {boundary(site): (-1)**site[0] if fourier_sign else 1
                    for site in SITES}
    # Work with the unnormalized sum and divide by V for reporting.
    second_moment = expectation_with_density(coefficients, weighted, tilt)
    mean = tilt * coefficients[weighted]
    variance = second_moment - mean**2
    residual = 0
    protected_count = 0
    for shift in SITES:
        wall = wall_edges(shift)
        protected_count += weighted & wall == 0
        observed = {m: c for m, c in coefficients.items() if m & ~wall == 0}
        if weighted & ~wall == 0:
            # Tilt is measurable on the wall. The conditional mean is the
            # product-Haar projection; the wall marginal retains the tilt.
            projected_second = expectation_with_density(observed, weighted, tilt)
        else:
            # Wall marginal is Haar. The conditional mean is the wall
            # projection of F*(1+t*chi_weighted).
            projected = dict(observed)
            for mask, value in coefficients.items():
                shifted_mask = mask ^ weighted
                if shifted_mask & ~wall == 0:
                    projected[shifted_mask] = projected.get(shifted_mask, 0) + tilt * value
            projected_second = sum(v*v for v in projected.values())
        residual += second_moment - projected_second
    residual /= volume  # average over translations
    protection = Fraction(protected_count, volume)
    assert protection == Fraction((SIDE - 2)**2 * (SIDE - 1), SIDE**3)
    # At most one weighted plaquette can touch a selected support. Therefore
    # e^(-D) >= e^(-2b) = 1/3; our 343-color estimate applies.
    floor = protection * Fraction(1, 3 * 343)
    assert floor <= residual / volume <= variance / volume <= 1
    return protection, variance / volume, residual / volume, floor


if __name__ == "__main__":
    for alternating in (False, True):
        result = residual_ratio(alternating)
        print("alternating =", alternating)
        print("protection, susceptibility, residual, proved floor =", *result)
