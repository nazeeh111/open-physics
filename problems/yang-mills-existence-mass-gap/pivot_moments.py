"""Midpoint quadrature for the conditional action innovation on an SU(2) link."""
from math import exp, sqrt


def moments(kappa, steps=16000):
    # Set y=x². The exponential tail beyond 64 is negligible for this comparison.
    dx = sqrt(min(2 * kappa, 64)) / steps
    sums = [0.0, 0.0, 0.0]
    for j in range(steps):
        x = (j + 0.5) * dx
        y = x * x
        weight = 2 * x * exp(-y) * sqrt(y * (2 - y / kappa))
        for moment in range(3):
            sums[moment] += weight * y**moment
    mean = sums[1] / sums[0]
    return mean, sums[2] / sums[0] - mean**2


if __name__ == "__main__":
    print("kappa    mean         variance     noise intensity")
    for kappa in (2, 16, 128, 1024, 8192):
        mean, variance = moments(kappa)
        print(f"{kappa:5}    {mean:.8f}   {variance:.8f}   {variance / 8:.8f}")
    assert abs(mean - 1.5) < 0.001 and abs(variance / 8 - 3 / 16) < 0.001
