#!/usr/bin/env python3
"""Floating-point check of signed thermal response through a level crossing.

Run with python3 signed_response_check.py. No third-party dependencies.
The endpoint calculation integrates inverse levels in the entropy variable.
The independent response calculation integrates magnetic means over time
cells and coupling. The model is a three-energy transfer, not a Wilson law.
"""

from math import exp, fsum, log

# Four-point Gauss-Legendre quadrature on [-1,1].
POSITIVE_NODES = (
    (0.8611363115940526, 0.3478548451374538),
    (0.3399810435848563, 0.6521451548625461),
)
NODES = [(sign * x, w) for x, w in POSITIVE_NODES for sign in (-1, 1)]
LOW, HIGH = 0.35, 0.95
# Each entry is (uncoupled energy, spatial action, multiplicity).
LEVELS = ((0.0, 0.14, 1), (0.03125, 0.20, 6), (0.152, 0.008, 3))


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def quadrature(a, b, f):
    return (b - a) * fsum(w * f((a + b + x * (b - a)) / 2) for x, w in NODES) / 2


def phi(y):
    return 6 * (y - LOW) * (HIGH - y) / (HIGH - LOW) ** 3


def cell(period, q, d, next_q, next_d):
    curvature = q - next_q
    check(curvature > 0, "strict curvature")
    lo, hi = max(LOW, next_q), min(HIGH, q)
    x1 = period + (q - hi) / curvature
    x2 = period + (q - lo) / curvature
    mean_log_period = quadrature(
        lo, hi, lambda y: phi(y) * log(period + (q - y) / curvature)
    )
    response = -quadrature(
        x1,
        x2,
        lambda x: (
            phi(q - curvature * (x - period)) * (d + (x - period) * (next_d - d)) / x
        ),
    )
    mass = quadrature(x1, x2, lambda x: phi(q - curvature * (x - period)) * curvature)
    return mean_log_period, response, mass


def sample(coupling):
    # Use log L = 1. Subtract the ground energy in log Z only.
    energies = [(u + coupling * (v - LEVELS[0][1]), v, n) for u, v, n in LEVELS]

    def thermal(period):
        weights = [(n * exp(-period * u), v) for u, v, n in energies]
        total = fsum(x for x, v in weights)
        return log(total), fsum(x * v for x, v in weights) / total

    def values(period, current, following):
        q = (period + 1) * current[0] - period * following[0]
        d = period * (period + 1) * (current[1] - following[1])
        return q, d

    period = 1
    current, following = thermal(1), thermal(2)
    q, d = values(period, current, following)
    check(q > HIGH, "unattained high level")
    mean_log_period = 0.0
    response = 0.0
    mass = 0.0
    while q > LOW:
        current, following = following, thermal(period + 2)
        next_q, next_d = values(period + 1, current, following)
        if next_q < HIGH:
            mean_i, response_i, mass_i = cell(period, q, d, next_q, next_d)
            mean_log_period += mean_i
            response += response_i
            mass += mass_i
        period += 1
        q, d = next_q, next_d
        check(period < 10000, "counter did not reach lower level")
    check(abs(mass - 1) < 1e-11, "level measure has wrong mass")
    return mean_log_period, response


def main():
    change = sample(1)[0] - sample(0)[0]
    print("endpoint difference", change)
    for count in (50, 200, 800):
        terms = [
            quadrature(i / count, (i + 1) / count, lambda b: sample(b)[1])
            for i in range(count)
        ]
        total = fsum(terms)
        unsigned = fsum(abs(x) for x in terms)
        print(
            "intervals",
            count,
            "signed",
            total,
            "error",
            total - change,
            "absolute sum",
            unsigned,
        )
        check(min(terms) < 0 < max(terms), "expected both signs")
        check(abs(total - change) < 1e-6, "signed response discrepancy")
        check(unsigned > 10 * abs(change), "weak cancellation control")


if __name__ == "__main__":
    main()
