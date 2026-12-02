"""Check the Gaussian wall variance bound on small periodic spatial tori.

Run with Python 3.8 or newer. Only the standard library is required.
Every spatial Fourier mode is tested against the lower bound. The constant
mode provides the upper-bound witness for the infimum of the ratios.
"""

from cmath import exp
from itertools import product
from math import pi, prod, sin, sqrt


def check_torus(cell_width, side, mass, spacing, dimension):
    if side < 3 or cell_width < 2 or side % cell_width != 0:
        raise ValueError("The cell width must divide the torus side")
    if min(mass, spacing, dimension) <= 0:
        raise ValueError("Mass, spacing and spatial dimension must be positive")

    eigenmodes = list(product(range(1, cell_width), repeat=dimension))
    dirichlet_energies = [
        sqrt(mass**2 + 4 / spacing**2 * sum(
            sin(pi * index / (2 * cell_width))**2 for index in mode
        ))
        for mode in eigenmodes
    ]
    # Squared inner product of a unit-modulus wave with one normalized sine.
    overlaps = {}
    for index in range(1, cell_width):
        for wave in range(side):
            coefficient = sum(
                sin(pi * index * x / cell_width) * exp(2j * pi * wave * x / side)
                for x in range(1, cell_width)
            )
            overlaps[index, wave] = 2 / cell_width * abs(coefficient)**2

    first_energy = min(dirichlet_energies)
    lower = 2**(-dimension) * mass / first_energy
    upper = (1 - 1 / cell_width)**dimension * mass / first_energy
    tolerance = 1e-12
    smallest = float("inf")
    for wave in product(range(side), repeat=dimension):
        energy = sqrt(mass**2 + 4 / spacing**2 * sum(
            sin(pi * coordinate / side)**2 for coordinate in wave
        ))
        weighted_sum = sum(
            prod(overlaps[i, k] for i, k in zip(mode, wave)) / local_energy
            for mode, local_energy in zip(eigenmodes, dirichlet_energies)
        )
        ratio = energy * weighted_sum / cell_width**dimension
        if not lower - tolerance <= ratio <= 1 + tolerance:
            raise AssertionError((wave, ratio, lower))
        if not any(wave) and ratio > upper + tolerance:
            raise AssertionError(("constant mode", ratio, upper))
        smallest = min(smallest, ratio)
    return lower, smallest, upper


if __name__ == "__main__":
    print("width side mass     lower      minimum    upper")
    for width, mass in product((3, 4), (0.01, 1.0)):
        side = 2 * width
        lower, actual, upper = check_torus(width, side, mass, 1 / width, 3)
        print(f"{width:5d} {side:4d} {mass:4.2f} {lower:10.7f} {actual:10.7f} {upper:10.7f}")
