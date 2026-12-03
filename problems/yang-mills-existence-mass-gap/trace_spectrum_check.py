"""Checks in the paper's standard free scalar kernel normalization. Uses stdlib."""
from math import cos, cosh, exp, expm1, factorial, pi, sinh, tanh


def tower(q, theta, cutoff):
    return sum(1/(q*q + (2*pi*n + theta)**2) for n in range(-cutoff, cutoff+1))


def closed(q, theta):
    return sinh(q)/(2*q*(cosh(q)-cos(theta)))


def integrated_mixture(q, steps):
    angles = ((j+0.5)*pi/steps for j in range(steps))
    return sum(closed(q, a)*2*(1-cos(a))**2/3 for a in angles)/steps


def mixed(q):
    # 1-4e^-q/3+e^-2q/3=(1-e^-q)(1-e^-q/3).
    return -expm1(-q)*(1-exp(-q)/3)/(2*q)


if __name__ == "__main__":
    for q in (0.125, 1, 4, 16):
        gapped = closed(q, 2*pi/3)
        assert abs(tower(q, 2*pi/3, 50000)-gapped) < 2e-6
        assert abs(integrated_mixture(q, 4096)-mixed(q)) < 1e-12
        assert abs(gapped-mixed(q)) < 3*exp(-q)/q
        print(f"Q={q:g} fixed={gapped:.10f} mixed={mixed(q):.10f}")
    assert abs(mixed(1e-5)-1/3) < 1e-10
    # Integrate z first in ∫z⁶ K₁(z)dz to obtain 6!∫sech⁶(u)du.
    du = 0.001
    moment = factorial(6)*du*sum(cosh((j+0.5)*du)**-6 for j in range(16000))
    assert abs(moment-384) < 1e-9
    print(f"Bessel moment {moment:.10f}; expected 384.")
