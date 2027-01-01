"""Read the clock schedules and compute display coordinates for the atlas."""
from math import erf, exp, pi, sqrt
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1] / 'investigations' / 'transportclock'
N = 50
SCALE = 10**9


def schedule(name):
    rows = [list(map(int, line.split())) for line in (SOURCE / name).read_text().splitlines()]
    if len(rows) != N or any(len(row) != N or min(row) <= 0 or sum(row) != SCALE for row in rows):
        raise ValueError(f'Invalid clock rates in {name}')
    balanced = all(sum(column) == SCALE for column in zip(*rows))
    if balanced != (name == 'allocation.txt'):
        raise ValueError(f'Unexpected column sums in {name}')
    return rows


def radius(j):
    # Display only. See transport.tex and verify.quantile for the enclosure.
    # Radii follow (8/25) chi_5 in units of the radius of a unit-volume ball.
    lo, hi = 0., 6.
    for _ in range(55):
        x = (lo + hi) / 2
        mass = erf(x / sqrt(2)) - sqrt(2 / pi) * x * (1 + x*x / 3) * exp(-x*x / 2)
        if mass < j / N:
            lo = x
        else:
            hi = x
    return round(8 * hi / 25, 9)


data = dict(balanced=schedule('allocation.txt'), free=schedule('free.txt'),
            radii=[0] + [radius(j) for j in range(1, N)])
