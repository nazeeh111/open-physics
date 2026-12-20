"""Numerical and exact comparisons for Spacelike transfers at fixed frequency.

The examples are measures and orbits, not a sample of Wilson theory.
Run with python3 -ISB fixed_frequency_check.py.
"""
from fractions import Fraction as Q
from math import sqrt, isclose, fsum, log2, hypot
from random import Random


def test_caps():
    # Normalized atom masses. Test both current and curl at several energy
    # scales by integrating the shell kernels, including an atom at the cut.
    cases = 0
    for beta in (0, 0.0625):
        for atom in (0, 1, 2):
            for j in (2, 6, 12):
                s = 2.0**-j
                d = s * 2.0**(-3*j)
                grid = (0.25*d, d, 1.01*d, 0.6*s, s, 1.5*s, 3*s)
                # Weights against rho_i/sigma^2. Remove 12*pi^2 in w_J
                # and 4*pi^2 in the curl. Null and spin-0 never enter D.
                masses = [(r*r, r*(atom != 0), r*r*(atom != 1)) for r in grid]

                def f2(R):
                    return beta + fsum(2*x+y for z, x, y in masses if z <= R*R)

                def densities(E, R):
                    wj = beta * E**5
                    wd = 0.0
                    for sig, x, y in masses:
                        if sig > R*R or sig >= E*E:
                            continue
                        k = sqrt(E*E-sig)
                        wj += k**3*(sig*x+E**2*(2*x+y)/3)
                        wd += k**5*sig*x
                    return wj, wd

                delta = s / 384
                vals = [densities((i+0.5)*delta, s) for i in range(384)]
                assert delta*fsum(a for a, _ in vals) <= s**6*f2(s)
                assert delta*fsum(b for _, b in vals) <= s**8*f2(s)
                targets = [densities(s+(i+0.5)*delta, d)[0] for i in range(384)]
                assert delta*fsum(targets) >= 0.2*s**6*f2(d)
                # Check the boundary atom before adding the null term.
                # Its increment can fall below one ulp of beta.
                def atoms(R):
                    return fsum(2*x+y for z, x, y in masses if z <= R*R)
                assert atoms(d) > atoms(0.999*d)
                cases += 1
    return cases


def test_exponents():
    # The scale choice is permitted all the way up to 1 from below.
    # Test the floor-loss inequality at the endpoint and near critical.
    n = 0
    for g in [Q(1, 4), Q(3, 4), 1 - Q(1, 2**40)]:
        eta, eps = (1+g)/4, (1-g)/8
        for h in map(lambda i: Q(i, 17), range(18)):
            power_q = eta*4 + (1+eta)*(h+eps)
            part1 = (7+2*h-2*eps)*eta-5*eta
            part2 = (3+h-eps)*eta+h-1-eps
            power_upper = 1+(1-eta)*(1-eps)+min(part1, part2)
            assert power_upper-power_q == 1-2*eta-(3+eta)*eps > 0
            assert 2*eta > g and part1 > part2
            n += 1
    return n


def test_orbits():
    # In the frame with zero time transfer, put the transfer along +x.
    # Parametrize the final boost by its light-cone dilation, with the
    # small incoming plus component computed without subtraction.
    rng = Random(196331)
    n = 0
    for j in (5, 15, 32, 77):
        B = 2.0**(-j)
        s = B**0.4
        for tau in (0.2, 2, 7):
            R = hypot(tau, B)
            grow = (R+tau)/B
            for l in range(50):
                u = (B*s*rng.random())**2 if l % 3 != 0 else 0
                v = (s*rng.random())**2 if l % 5 != 0 else 0
                a = (v-u+B*B)/2
                z = hypot(a, B*sqrt(u))
                assert a >= B*B/4
                lo = (z+a)/B
                hi = u/lo
                e = (hi*grow+lo/grow)/2
                assert isclose(e, a/(R+tau)+R*u/(z+a), rel_tol=1e-13)
                # For v>0 reconstruct the other mass by shifting the two
                # light-cone variables separately in the zero-frequency frame.
                assert isclose((lo-B)*(hi+B), v, rel_tol=1e-11, abs_tol=1e-25)
                assert e <= (2/tau+4*R)*s*s
                if u == v == 0:
                    assert isclose(e, B*B/(2*(R+tau)), rel_tol=1e-13)
                n += 1
    return n


def spectral_patch():
    # Rapid weights of a filter near the cone are held fixed in the
    # period limit. A simultaneous limit can introduce any desired error.
    for j in range(3, 44):
        B = Q(1, 2**j)
        for t in (Q(1, 7), Q(1), Q(5)):
            P = 2/(t*B*B)
            assert 2/(B*B*P) == t
    # Contrast two nested length scales for the equal-mass cost.
    m = 0.1
    costs = []
    for j in range(10, 40, 5):
        B = 2.0**(-j)
        t = 0.75
        R = hypot(t, B)
        E = (R*hypot(1, 2*m/B)-t)/2
        costs.append(E)
    assert min(costs) > 75 and log2(costs[-1]/costs[0]) > 24
    return len(costs)


if __name__ == "__main__":
    print("Integrated atomic tests", test_caps())
    print("Exact loss budgets", test_exponents())
    print("Two-frame minimum comparisons", test_orbits())
    print("Fixed positive mass near a null difference", spectral_patch())
