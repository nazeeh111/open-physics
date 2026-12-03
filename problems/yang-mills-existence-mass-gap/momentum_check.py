"""Compare stochastic and physical free-field thresholds at fixed momentum."""

from math import floor, hypot, isclose, sqrt


def stochastic(n, mass, momentum_squared):
    return n * mass**2 + momentum_squared / n


def physical(n, mass, momentum_squared):
    return sqrt(n**2 * mass**2 + momentum_squared)


def discrete_minimum(n, total, steps_per_unit, energy):
    """Dynamic programming in one spatial dimension, with total units fixed.

    For nonnegative total one can use nonnegative momenta: redistributing a
    positive-negative pair towards zero preserves its sum and lowers its cost.
    Orthogonal spatial components and Euclidean frequencies have minimum zero.
    """
    costs = [energy(k / steps_per_unit) for k in range(total + 1)]
    previous = [0.0] + [float("inf")] * total
    for _ in range(n):
        previous = [min(previous[target - k] + costs[k] for k in range(target + 1))
                    for target in range(total + 1)]
    return previous[total]


if __name__ == "__main__":
    p = 2.0
    print("order    stochastic m=0    stochastic m=1    physical m=1")
    for n in (1, 2, 3, 4, 8, 16):
        print(f"{n:5d}    {stochastic(n,0,p*p):14.8f}"
              f"    {stochastic(n,1,p*p):14.8f}    {physical(n,1,p*p):12.8f}")
        assert physical(n, 0, p * p) == p
        for resolution in (12, 24):
            total_units = round(p * resolution)
            lattice_st = discrete_minimum(n, total_units, resolution, lambda x: 1 + x*x)
            continuum_st = stochastic(n, 1, p*p)
            # Round each momentum up or down by less than one grid step.
            assert -1e-12 <= lattice_st - continuum_st <= n / resolution**2 + 1e-12
            lattice_ph = discrete_minimum(n, total_units, resolution, lambda x: hypot(1, x))
            assert -1e-12 <= lattice_ph - physical(n, 1, p*p) <= n / resolution + 1e-12
            if total_units % n == 0:
                assert isclose(lattice_st, continuum_st)
                assert isclose(lattice_ph, physical(n, 1, p*p))
    for mass in (0.125, 0.5, 2.0):
        for order in range(1, 24):
            p2 = mass**2 * order * (order + 1)
            candidates = [stochastic(n, mass, p2) for n in range(1, 30)]
            assert isclose(candidates[order - 1], candidates[order])
            assert isclose(candidates[order], min(candidates))
        for p2 in (0.25, 2.25, 10.0, 24.0):
            center = max(1, floor(sqrt(p2) / mass))
            two = min(stochastic(n, mass, p2) for n in (center, center + 1))
            assert isclose(two, min(stochastic(n, mass, p2) for n in range(1, 80)))
    print("Finite-grid infima and adjacent-order crossings verified.")
