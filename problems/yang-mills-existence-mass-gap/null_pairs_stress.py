#!/usr/bin/env python3
"""Finite scalar checks for null-pair geometry and continuation estimates.

These checks do not verify locality, edge-of-the-wedge, operator support
or Wilson asymptotics. Run with Python 3 and assertions enabled.
"""
from fractions import Fraction as F
from itertools import product
from math import acosh, hypot, isclose, log, sqrt


def squared(v):
    """Light-cone coordinates (plus, minus, transverse squared norm)."""
    return v[0] * v[1] - v[2]


def arc_check():
    # k=(a,-d,0) and p=q+k. The transverse components coincide.
    cases = 0
    for a, d, qp, pm, scale, trans in product(
            (F(1, 8), F(1), F(17)), (F(1, 16), F(2), F(19)),
            (F(0), F(1, 7), F(5)), (F(0), F(1, 3), F(6)),
            (F(1, 100), F(1), F(9, 4), F(1000)), (F(0), F(1, 2), F(1))):
        t2 = trans * min(qp * (pm + d), (qp + a) * pm)
        p, q = (qp + a, pm, t2), (qp, pm + d, t2)
        b2 = a * d
        B2 = b2 * scale
        low, high = min(a, B2 / d) / 2, max(a, B2 / d) * F(101, 100)
        assert low < a < high and -B2 / low < -d < -B2 / high
        xstar = max(a, B2 / d)
        last = None
        for i in range(13):
            x = low + i * (high - low) / 12
            assert x * (-B2 / x) == -B2
            val = squared((q[0] + x, q[1] - B2 / x, t2))
            if last is not None:
                assert last < val
            last = val
        upper = squared((q[0] + xstar, q[1] - B2 / xstar, t2))
        if B2 >= b2:
            assert upper == squared(p) + (B2 - b2) * pm / d
            if not t2:
                assert upper <= scale * squared(p)
        else:
            assert upper == squared(p) + (b2 - B2) * p[0] / a
            assert upper <= p[0] * q[1] <= sum(p[:2]) * sum(q[:2])
        cases += 1
    # The ratio bound requires a frame with zero common transverse momentum.
    p = (F(2), F(1), F(2))
    assert squared(p) == 0 and squared((F(5), F(1), F(2))) > 0
    return cases


def strip_check():
    # In units s=1, p^2<=kappa*b^2<=1/8. Use rational lower bounds.
    cases = 0
    for e, rad, u, v, cosine in product(
            (F(1), F(5, 4), F(2)), (F(7, 2), F(4), F(5), F(6)),
            (F(0), F(1, 16), F(1, 8)), (F(0), F(1, 3), F(1)),
            (F(-2, 3), F(-1, 2), F(0), F(1, 2), F(2, 3))):
        bound = 2 * e * rad * (1 - abs(cosine)) - u - v
        actual = 2 * (float(e) * sqrt(rad**2 + v)
                      - float(rad * cosine) * sqrt(e**2 - u)) - float(u + v)
        assert bound >= F(29, 24) > 1
        assert float(bound) <= actual + 1e-12 and actual <= 64 + 1e-12
        cases += 1
    # A collinear pair of future null momenta has zero invariant separation.
    assert 2 * (1 * 5 - 1 * 5) == 0
    return cases


def tube_check():
    """Exact polynomial test, including roots and near-real directions."""
    cases = 0
    c = F(1, 100)
    for x, y, r, (a, b) in product(
            (F(-15), F(-4), F(0), F(9, 2), F(15)),
            tuple(sign * value for sign in (-1, 1)
                  for value in (F(1, 10**8), F(1, 8), F(1, 2), F(4), F(15))),
            (F(1, 10**12), F(1, 64), F(1, 4), F(7, 8)),
            ((0, 0), (1, 0), (-1, 0), (0, -1), (0, 1),
             (F(-3, 5), F(4, 5)), (F(-3, 5), F(-4, 5)))):
        if x*x + y*y >= 16**2:
            continue
        real = r + a*c*r*abs(y)
        imag = b*c*r*abs(y)
        assert (real-r)**2 + imag**2 <= (c*r*abs(y))**2
        inner = real - x*imag/y - imag**2/(4*y*y)
        lhs = (x*x+y*y+real)**2 - ((x*x-y*y+real)**2 + (2*x*y+imag)**2)
        assert lhs == 4*y*y*inner and inner > r/2
        assert x*x + y*y + real > 0
        cases += 1
    # Omitting |Im z| from the Cauchy radius violates tube containment.
    x, y, r = 4, F(1, 10**6), F(1, 8)
    assert r - x*c*r/y - (c*r)**2/(4*y*y) < 0
    return cases


def coefficient_check():
    # Three circles centered at 4.5. All radii are dimensionless.
    # Work in log units since the threshold can be very small.
    cases = 0
    for delta, rho, K in product((1e-8, 0.02, 0.2), (1e-12, 0.05), (100, 1e5)):
        theta = log(8 / 6) / log(8 / delta)
        assert 0 < theta < 1
        logr = log(rho) - ((1 - theta)*log(K) + log(4)) / theta
        log_radius = (1 - theta) * (logr - log(K)) + theta * log(rho)
        assert log_radius > logr + log(2)
        assert isclose(log_radius - logr, log(4), abs_tol=1e-11)
        # A local radius shrinking as r would not give the conclusion.
        assert (1 - theta) * (logr - log(K)) + theta * logr < logr
        cases += 1
    return cases


def chebyshev_check():
    # For sqrt(mu/delta)=q, the ellipse root is exactly (1+q)/(1-q).
    cases = 0
    for local_radius in (1e-12, 1e-6, 1e-3, .125):
        theta = log(6.5 / 5.75) / log(6.5 / local_radius)
        limit = theta * log(2) / 2
        for q in (F(1, 10**6), F(1, 10000), F(1, 2)):
            x = -(1 + q*q) / (1 - q*q)
            root = (1 + q) / (1 - q)
            assert -(root + 1 / root) / 2 == x
            previous, current = F(1), x
            for j in range(1, 17):
                assert current == (-1)**j * (root**j + 1 / root**j) / 2
                previous, current = current, 2 * x * current - previous
            assert (log(float(root)) < limit) == (q < F(1, 2))
            if q >= F(1, 10000):
                assert isclose(acosh(-float(x)), log(float(root)), abs_tol=1e-10)
            cases += 1
    return cases


def massive_check():
    cases = 0
    for B, mu, tau in product((0.125, 1, 16, 1024), (0.125, 1, 2), (0.125, 1, 32)):
        m = 2 * mu
        R = hypot(tau, B)
        d = B*B/(2*(R + tau))
        D = ((R * hypot(1, 2*m/B) - tau)/2 if 2*m*tau < B*B else m)
        assert D > d and D + 1e-11 >= m
        radius = sqrt(max(0, D*D - m*m)) + sqrt((D + tau)**2 - m*m)
        assert radius >= R - 1e-9
        if 2*m*tau < B*B:
            assert isclose(radius, R, abs_tol=1e-9)
        # At fixed k, two null endpoints with any common transverse momentum.
        for w in (0, .125, 2):
            E = (R * hypot(1, 2*w/B) - tau)/2
            longitudinal = (tau*E - B*B/2)/R
            assert isclose(E**2, longitudinal**2 + w**2, abs_tol=1e-9)
            assert isclose((E + tau)**2, (longitudinal + R)**2 + w**2, abs_tol=1e-9)
            assert E >= d - 1e-11
        # One common spectator in the even sector of a free massive scalar.
        spectator = 2*mu**2 + mu*hypot(2*mu, B)
        assert spectator > m*m
        assert isclose((mu + hypot(mu, B/2))**2 - (B/2)**2,
                       spectator, rel_tol=1e-10)
        assert spectator <= m*m + m*B/2
        cases += 1
    return cases


def completion_check():
    """Vertical segment and lifted-convex-hull tests at massive rest."""
    cases = 0
    for m, ratio, b_over_m in product((.25, 1., 7.), (1., 1.25, 1.875, 2.),
                                      (.125, .5, 1., 5., 64.)):
        M, B = m * ratio, m * b_over_m
        lower = -B**2 / M
        R = hypot(B, lower)
        h = -R**2 / (m + hypot(m, R))
        assert -R < lower <= h + 1e-9 < R
        cap = m**2 + B**2 * (2*m/M - 1)
        for j in range(13):
            time = lower + (h - lower)*j/12
            a = R - time
            u = (m + a) * (m - B**2 / a)
            assert R**2 - time**2 >= B**2 - 1e-6
            assert m**2 - 1e-6 <= u <= cap + 1e-6
            center = M/2 + (m - M/2)*j/12
            sheet = -R**2 / (center + hypot(center, R))
            assert lower - 1e-9 <= sheet <= h + 1e-9
            r = R*j/4
            assert m - hypot(m, r) + abs(r - R) < hypot(M, R)
            cases += 1
        # Slightly inside the hypothetical enlarged interval the positive
        # time is strictly inside the original upper graph at zero radius.
        t = (lower - R) / 2
        T = t - R**2/t
        assert 0 < T < M
        w = T/(T - t)
        assert 0 < w < 1
        assert abs(w*t + (1-w)*T) < 1e-9
        assert abs(w*(t*t - R*R) + (1-w)*T*T) < 1e-6
    return cases


def main():
    if not __debug__:
        raise SystemExit("Assertions require Python without -O")
    for name, test in (
            ("Light-cone arc", arc_check),
            ("Angular separation", strip_check),
            ("Complex tube", tube_check),
            ("Taylor continuation radius", coefficient_check),
            ("Chebyshev continuation radius", chebyshev_check),
            ("Massive threshold and spectator", massive_check),
            ("Massive completion", completion_check)):
        print(f"{name}   {test()} cases passed")
    print("Finite scalar controls only. No operator or Wilson estimate is certified.")


if __name__ == "__main__":
    main()
