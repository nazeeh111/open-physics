"""Flat SU(2) curl-Hessian traces. These checks do not sample the Wilson measure."""
from itertools import product
from math import pi, sin, expm1, log1p, isclose


def bounds(side, degrees):
    # Fourier transverse eigenvalue has multiplicity nine per nonzero momentum.
    frequencies = [4*sin(pi*k/side)**2 for k in range(side)]
    spectrum = [sum(wave) for wave in product(frequencies, repeat=4)]
    scale = 9 / side**4

    def lower(values):
        a = scale * sum(values)
        b = scale * sum(v*v for v in values)
        return a*a/(2*b)

    assert isclose(scale*sum(spectrum), 72, rel_tol=1e-12)
    assert isclose(scale*sum(x*x for x in spectrum), 648, rel_tol=1e-12)
    print(f"side={side}, linear-current bound={lower(spectrum):.9f}")
    for m in degrees:
        # λP_m(λ)=1−(1−λ/16)^m.
        values = [1.0 if x >= 16 else -expm1(m*log1p(-x/16)) for x in spectrum]
        print(f"  degree parameter {m:3d}: {lower(values):.9f}")
        assert lower(values) <= 4.5*(1-1/side**4) + 1e-11


if __name__ == "__main__":
    for lattice_side in (4, 8, 16):
        bounds(lattice_side, (1, 4, 16, 64))
