"""Exact two-boundary projection calculation for a three-state transfer chain."""

from fractions import Fraction as Q
from itertools import product


def transition(x, y):
    return (Q(x == y) + Q(1, 3)) / 2


def main():
    # Avoid irrational normalization. Divide second moments by Var(f) below.
    f = (-1, 0, 1)
    variance = sum(value * value for value in f) * Q(1, 3)
    eigenvalue = Q(1, 2)
    bridge_error = Q(0)
    linear_error = Q(0)
    improvement = Q(0)
    stationary_mass = Q(0)
    for left, right in product(range(3), repeat=2):
        joint = [Q(1, 3) * transition(left, mid) * transition(mid, right)
                 for mid in range(3)]
        mass = sum(joint)
        stationary_mass += mass
        bridge = sum(probability * value for probability, value in zip(joint, f)) / mass
        linear = eigenvalue * (f[left] + f[right]) / (1 + eigenvalue**2)
        bridge_error += sum(p * (value - bridge)**2 for p, value in zip(joint, f))
        linear_error += sum(p * (value - linear)**2 for p, value in zip(joint, f))
        improvement += mass * (bridge - linear)**2

    integrated_variance = variance * (1 + eigenvalue**2) / (1 - eigenvalue**2)
    assert stationary_mass == 1
    assert improvement == linear_error - bridge_error
    assert improvement / variance == Q(1, 360)
    assert bridge_error / integrated_variance == Q(43, 120)
    assert linear_error / integrated_variance == Q(9, 25)
    print("Nonlinear improvement per unit variance:", improvement / variance)
    print("Bridge upper bound:", bridge_error / integrated_variance)
    print("Linear upper bound:", linear_error / integrated_variance)


if __name__ == "__main__":
    main()
