#!/usr/bin/env python3
"""Independent exact scalar controls for the null-pair referee report.

Run with stock Python 3. No file, network, package or manuscript dependency.
All cases use rational arithmetic. A passing run cannot certify an analytic
continuation theorem, an operator domain or a Wilson asymptotic estimate.
"""

from fractions import Fraction as Q
from itertools import product


def endpoint():
    """Perturb a future null displacement, then rederive its null comparison."""
    cases = 0
    for massless, energy, defect, speed, length in product(
        (False, True), (10, 33, 97), (0, Q(1, 64), Q(1, 16)),
        (Q(999, 1000), Q(31, 32)), (Q(1, 8), Q(1), Q(5))
    ):
        # p=(1,-1) or (1,0).  q=(energy, energy-defect).
        px = -Q(int(massless))
        qx = energy - defect
        u, v = 1 - px**2, energy**2 - qx**2
        t, x = 1 - energy, px - qx
        b2 = x**2 - t**2
        assert 0 <= u <= b2 / 8 and v >= 0
        end_t, end_x = t + length, x - speed * length
        B2 = end_x**2 - end_t**2
        assert B2 > b2 and B2 > v
        assert end_t - t > abs(end_x - x)
        # Same target with an exactly null displacement.
        null_shift = (B2 - b2) / (-2 * (t + x))
        assert (t + null_shift)**2 - (x - null_shift)**2 == -B2
        assert (1 + null_shift)**2 - (px - null_shift)**2 < B2
        assert (1 + length)**2 - (px - speed * length)**2 < B2
        assert -2 * (t + x) * null_shift == B2 - b2
        # x is negative. Use a positive coordinate y=K^0-K^1.
        upper = end_t - end_x
        lower = min(t - x, B2 / (-t - x)) / 2
        assert lower < t - x < upper and -B2 / lower < t + x < -B2 / upper
        last = None
        for j in range(9):
            y = lower + (upper - lower) * j / 8
            Kt, Kx = (y - B2 / y) / 2, (-y - B2 / y) / 2
            value = (energy + Kt)**2 - (qx + Kx)**2
            assert Kt**2 - Kx**2 == -B2 and value < B2
            assert last is None or value > last
            last = value
        cases += 1
    return cases


def cosine():
    """Compute exact cosine integrals by Laurent expansion and extrapolate."""
    cases = 0
    for n in (30, 45, 68, 90):
        # r=(13/2)(23/26)^n gives exactly theta=1/n in the manuscript.
        r = Q(13, 2) * Q(23, 26)**n
        assert 0 < r < Q(1, 4)
        delta = r / 8
        q = Q(1, 10*n)
        mu = delta * q**2
        c, d = (delta + mu) / 2, (delta - mu) / 2
        # Compare the ellipse through zero to a=2^(1/(2n)) without logs.
        assert ((1 + q) / (1 - q))**(2*n) < 2
        bad = Q(1, 2*n)
        assert ((1 + bad) / (1 - bad))**(2*n) > 2
        for z, degree in product((Q(0), Q(3, 5), Q(-4, 5)), (1, 4, 7, 10)):
            # G(z,w)=(1+z)(1+z^2+w)^degree.  For v=exp(it), the
            # coefficients of v^j and v^-j are both A_j/2 for j>0.
            coefs = {0: 1 + z}
            for _ in range(degree):
                nxt = {}
                for exponent, val in coefs.items():
                    for shift, factor in ((0, 1 + z*z + c), (1, d/2), (-1, d/2)):
                        nxt[exponent+shift] = nxt.get(exponent+shift, 0) + val * factor
                coefs = nxt
            assert all(coefs[j] == coefs[-j] for j in coefs)
            for w in (0, mu / 3, mu, c, delta):
                x = (w - c) / d
                total = coefs[0]
                a, b = Q(1), x
                for j in range(1, degree+1):
                    total += 2 * coefs[j] * b
                    a, b = b, 2*x*b - a
                assert total == (1 + z) * (1 + z*z + w)**degree
                assert total + coefs[0] != total  # wrong constant mode
                cases += 1
    return cases


def tube_and_charge():
    """Prescribe the complex square root, then recover w exactly."""
    cases = 0
    for x, y, ratio in product(
        (Q(-3), Q(0), Q(9, 2)), (Q(-7, 2), Q(-1, 512), Q(1, 8), Q(6)),
        (Q(1, 3), Q(31, 32), Q(1023, 1024))
    ):
        u, v = x / ratio, y * ratio
        w = u*u - v*v - x*x + y*y
        assert w > 0 and u*v == x*y
        assert y*y - v*v == 2*w*y*y / (x*x + y*y + w + u*u + v*v)
        for sign in (-1, 1):
            assert abs(sign*v) < abs(y)
        cases += 1
    for scale, q, t in product((Q(1, 32), Q(3)), (-2, 5), (Q(1, 5), Q(1, 53))):
        # At z=+/-it the half-line integrals at zero spatial frequency
        # are +/-s^3 Q/t.  Continuous root symmetrization cannot keep this pole.
        upper = scale**3 * q / t
        lower = -upper
        assert t * (upper - lower) == 2 * scale**3 * q
        assert t * (upper + lower) == 0
        cases += 1
    return cases


def thermal_margin():
    """Bracket the energy root without using the radical formula."""
    cases = 0
    for tau, d, scale, i, j in product(
        (Q(1, 101), Q(2), Q(41)), (Q(1, 500), Q(1, 4), Q(9)),
        (Q(1, 100), Q(1, 2)), (0, 1, 9, 10), (0, 1, 9, 10)
    ):
        R = tau + 2*d
        B2 = R*R - tau*tau
        ceiling = B2 * scale
        u, v = ceiling*i/10, ceiling*j/10
        a = (B2 + v - u) / 2
        assert a >= B2 / 4
        # R^2 times the input on-shell residual in the chosen frame.
        def residual(E):
            return R*R*(E*E - u) - (tau*E - a)**2
        margin = d + ceiling * (1/(2*(R+tau)) + 2*R/B2)
        assert residual(d) <= 0 < residual(margin)
        assert residual(d) == -R*d*v - R*(R-d)*u - (v-u)**2/4
        assert (residual(d) == 0) == (i == j == 0)
        assert 2*B2*d + 2*tau*a > 0
        cases += 1
    return cases


def trace_and_phases():
    """A finite transition saturating the input threshold and a phase control."""
    cases = 0
    for period, b in product((20, 40, 80, 160), (1, 2, 3)):
        w = 2
        v0 = period//2 - w
        levels = ((0, 0), (1, -1), (3, 3), (4, -2), (6, 2))
        Z = sum(Q(1, 2)**(period*e) for e, _ in levels)
        moved, heat, reversed_heat, patch, norm = (Q(0),)*5
        for i, (ei, pi) in enumerate(levels):
            for j, (ej, pj) in enumerate(levels):
                amp = Q(1, 1 + i + j)
                difference = (ei-ej, pi-pj)
                mass = amp**2 * Q(1, 2)**(2*b*(ei-ej) + 2*v0*ej) / Z
                norm += mass
                if difference == (2, 4):
                    patch += mass
                    moved += mass * 2**(2*b*(ei-ej))
                    heat += amp**2 * Q(1, 2)**(2*v0*ej) / Z
                    reversed_heat += amp**2 * Q(1, 2)**(2*v0*ei) / Z
        assert heat == moved and 0 < reversed_heat < moved
        assert reversed_heat * 2**(4*v0) == heat
        W = patch/norm
        assert Q(1, 10**6) < W * 2**period < 2
        # A continuous detector on two supported characters has a fixed
        # strictly positive average. Dropping the light phase invalidates it.
        light, heavy = Q(1, 2)**period, Q(1, 2)**(3*period)
        avg = light / 7 + 6*heavy / 7
        assert avg > light / 7 > heavy
        cases += 1
    return cases


def hyperbola():
    """Exact lower and upper branch tests for analytic completion."""
    cases = 0
    for offset, R in product((Q(1, 8), Q(1), Q(13)), (Q(27), Q(211), Q(1025))):
        t = offset - R
        T = t - R**2/t
        assert T == 2*offset + offset**2/(R-offset)
        assert (t - T/2)**2 - R**2 == (T/2)**2
        cases += 1
    for X, ratio, mass_ratio in product(
        (Q(1, 16), Q(2), Q(17)), (Q(17, 16), Q(3, 2), Q(4)),
        (Q(1, 2), Q(7, 8), Q(1))
    ):
        R = ratio * X
        B2 = R**2 - X**2
        M = B2 / X
        m = M * mass_ratio
        assert (X + M/2)**2 - R**2 == (M/2)**2
        assert 2*m*X + X**2 >= R**2
        cap = m*m + B2 * (2*m/M - 1)
        assert (m + R + X) * (m - B2/(R+X)) == cap
        for i in range(1, 10):
            t = -X - (R-X)*i/10
            T = t - R**2/t
            assert 0 < T < M and (t - T/2)**2 - R**2 == (T/2)**2
            alpha = T/(T-t)
            assert alpha*t + (1-alpha)*T == 0
            assert alpha*(t*t-R*R) + (1-alpha)*T*T == 0
            wrong = -X*i/10
            assert wrong - R**2/wrong > M
            cases += 1
    return cases


def projected_strip():
    """Test the additional explicit planar proof in the report, in units s=1."""
    a, R, t = Q(2, 5), Q(6, 5), Q(-4, 5)
    assert t - R*R/t == 1
    first = second = count = 0
    for j in range(101):
        r = Q(j, 40)
        lo = min(a, t + abs(r - R))
        assert a-r <= lo <= a
        for u, h in product((Q(0), Q(1, 100), Q(1, 16)), range(41)):
            z = lo + h*(1-lo)/40
            q2 = u - 2*z + z*z - r*r
            if q2 >= 0:
                assert z < 0 and r >= Q(77, 160)
                assert q2 <= Q(69, 80) and r*r - z*z >= Q(9, 40)
                first += 1
            if z >= r:
                assert z*z - r*r <= 1
                assert 2*z - u - z*z + r*r >= Q(27, 80)
                second += 1
            count += 1
    assert first and second
    # If n is parallel to a null p, even an interior null point can
    # have zero invariant separation. The second exclusion then fails.
    z = r = Q(1, 2)
    assert min(a, t + abs(r-R)) < z < 1
    assert (1-r)**2 - (1-z)**2 == 0 < (1+r*r) - (1-z)**2
    return count


def ceiling():
    """Bound both masses after changing the invariant length in the report."""
    cases = 0
    V = Q(9)
    for B, u, r, z in product(
        (Q(1, 8), Q(1), Q(3), Q(9), Q(17)),
        (Q(0), Q(1, 800), Q(1, 64), Q(1, 16)),
        (Q(1, 2), Q(4, 5), Q(6, 5)), (Q(-4, 5), Q(-1, 4), Q(1, 2), Q(1))
    ):
        if u > V/(5*B**2) or z < min(Q(2, 5), Q(-4, 5)+abs(r-Q(6, 5))):
            continue
        # In s=1 units the original exterior is p=(1,p_perp).
        # q is the other leg, first as p-k and then as k.
        for E, q2, b2 in ((1-z, u-2*z+z*z-r*r, r*r-z*z),
                          (z, z*z-r*r, 2*z-u-z*z+r*r)):
            if E < 0 or q2 < 0:
                continue
            assert q2 < V and b2 > Q(1, 5)
            if B**2 >= b2:
                assert u*B**2/b2 <= 8*V/9 < V
            else:
                assert 4*E < V
            cases += 1
    assert cases > 0
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain active.")
    for check in (endpoint, cosine, tube_and_charge, thermal_margin,
                  trace_and_phases, hyperbola, projected_strip, ceiling):
        print(f"{check.__name__}   {check()} cases passed")
    print("Exact finite controls only. No operator, continuation or Wilson claim certified.")
