"""Exact finite-phase moments and a continuous phase-selection rate check."""

from fractions import Fraction
from math import exp, expm1, log


def finite_moment_test():
    # The conserved phase is uniform on three atoms. A centered two-state spin
    # in each atom has the indicated one-step transfer eigenvalue.
    phases = [Fraction(1, 4), Fraction(1, 2), Fraction(1)]
    eig = [Fraction(1), Fraction(3, 4), Fraction(1, 2)]
    lag = 4
    width = 2
    for degree in [0, 1, 2, 8, 32]:
        mark = [x**(2 * degree) for x in phases]
        norm = sum(mark)

        def c(t):
            return sum(w * r**t for w, r in zip(mark, eig)) / norm

        direct = sum(w * (1 - r**width)**2 * r**lag
                     for w, r in zip(mark, eig)) / norm
        assert c(lag) - 2 * c(lag + width) + c(lag + 2 * width) == direct


def rate(lag, degree, cells=20000):
    # Integrate the positive marked period-limit difference on [0,1]
    # with midpoints and a log-sum-exp step to avoid underflow.
    logs = []
    for i in range(cells):
        x = (i + 0.5) / cells
        logs.append(2 * degree * log(x) - lag * x + 2 * log(-expm1(-x)))
    peak = max(logs)
    log_int = (log(2 * degree + 1) - log(cells) + peak
               + log(sum(exp(v - peak) for v in logs)))
    return -log_int / lag


if __name__ == '__main__':
    finite_moment_test()
    for ratio in (0.0, 0.25, 0.5, 1.0):
        a = 2 * ratio
        limit = 0 if a == 0 else (a * (1 - log(a)) if a < 1 else 1.0)
        values = [rate(t, int(ratio * t)) for t in (32, 128, 512)]
        assert abs(values[-1] - limit) < 0.05
        print(f"degree/time={ratio:.2f}, finite rates "
              + ", ".join(f"{v:.6f}" for v in values) + f", limit {limit:.6f}")
