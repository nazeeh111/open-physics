"""Evaluate analytic bounds for the 2D U(1) control, with the standard library."""

from math import cos, exp, expm1, log, pi, sqrt


def zero_flux_interval(v, cutoff):
    exponent = 2 * pi**2 / v
    partial = 1 + 2 * sum(exp(-exponent * k**2) for k in range(1, cutoff + 1))
    first = exp(-exponent * (cutoff + 1)**2)
    ratio = exp(-exponent * (2 * cutoff + 3))
    remainder_bound = 2 * first / (1 - ratio)
    return 1 / (partial + remainder_bound), 1 / partial


def check_heat_kernel():
    t = 0.8
    for angle in (0, 0.7, pi):
        images = sum(exp(-(angle + 2 * pi * n)**2 / (2 * t))
                     for n in range(-16, 17)) / sqrt(2 * pi * t)
        fourier = (1 + 2 * sum(exp(-t * n**2 / 2) * cos(n * angle)
                               for n in range(1, 32))) / (2 * pi)
        assert abs(images - fourier) < 1e-14


if __name__ == "__main__":
    check_heat_kernel()
    g_squared = 4 * pi**2
    circumference = time_length = 1.0
    v = g_squared * circumference * time_length
    w_lo, w_hi = zero_flux_interval(v, 6)
    assert 0 < w_lo <= w_hi < 1
    print(f"limiting probability of Q=0 in [{w_lo:.12f}, {w_hi:.12f}]")
    print("inverse spacing, logTV bound, log sweep gap bound, physical gap")
    last = None
    for n in (16, 24, 32, 48, 64):
        a = 1 / n
        t = g_squared * a**2
        volume = n**2
        constant = 1 + 2 / expm1(v / 4)
        log_flux_error = log(2 * volume * constant) - pi**2 / (2 * t)
        error = exp(log_flux_error)
        variance_floor = (w_lo - error) * (1 - w_hi - error)
        assert w_lo > error and 1 - w_hi > error
        log_gap_bound = log(16 * volume * constant / variance_floor) - pi**2 / (8 * t)
        physical_gap = -log(exp(-n * t / 2)) / a
        assert abs(physical_gap - g_squared * circumference / 2) < 1e-12
        if last is not None:
            assert log_gap_bound < last
        last = log_gap_bound
        print(f"{n:3d} {log_flux_error:12.4f} {log_gap_bound:12.4f} {physical_gap:12.8f}")
