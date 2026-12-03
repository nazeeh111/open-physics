"""Haar-averaged raw SU(2) swap at two equal conditional intensities.

This integrates the conditional two-link control, without generating lattice
configurations. Requires NumPy. Increase quadrature order to check convergence.
"""
import math

import numpy as np
from numpy.polynomial.legendre import leggauss


def acceptance(kappa, order):
    nodes, weights = leggauss(order)
    angle = math.pi * (1 + nodes) / 2
    sine, cosine = np.sin(angle), np.cos(angle)
    tilted = weights * sine**2 * np.exp(-2 * kappa * np.sin(angle / 2)**2)
    tilted /= tilted.sum()
    total = 0.0
    for s, c, weight in zip(sine, cosine, tilted):
        # Conditional noises x,y about their own means; the remaining frame
        # is Haar. A favorable swap requires its first coordinate in a cap.
        length = np.sqrt((s - sine[:, None])**2
                         + 2 * s * sine[:, None] * (1 - nodes))
        radius = np.arctan2(length, c + cosine[:, None])
        cap = (radius - np.sin(radius) * np.cos(radius)) / math.pi
        total += weight * (tilted @ cap @ weights)
    # Factor two from swapping the replicas cancels the 1/2 for uniform
    # relative cosine of the independent three-dimensional noise directions.
    return total


if __name__ == '__main__':
    limit = 16 / (3 * math.pi**1.5)
    print('kappa,acceptance,scaled,change_in_scaled_on_refinement')
    for kappa in [4, 16, 64, 256]:
        coarse, fine = (acceptance(kappa, n) for n in (48, 80))
        print(f'{kappa},{fine:.10f},{kappa**1.5 * fine:.8f},'
              f'{kappa**1.5 * abs(fine-coarse):.2e}')
    print(f'asymptotic_scaled,{limit:.8f}')
