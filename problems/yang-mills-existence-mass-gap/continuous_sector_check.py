#!/usr/bin/env python3
"""Independent finite controls for continuous-sector.tex, stdlib only.

The combinatorial and rational examples are exact. The trigonometric
calculations are numerical checks. No infinite-volume or mass-gap bound
is inferred from the cases.
"""
from fractions import Fraction as F
from itertools import product
from math import atan, comb, cos, exp, isclose, log, pi, sin, sqrt


def cube_lp():
    # Maximize mass in the cube over all occupancy laws with vanishing
    # product of centered coordinates, by checking the two-point vertices.
    count = 0
    for n in range(2, 44):
        for m in range(1, n):
            f = F(m, n)
            z = [(-f)**(3-k)*(1-f)**k for k in range(4)]
            top = max(-z[i]/(z[3]-z[i]) for i in (0, 2))
            assert top == (f if 2*m <= n else f**3/(f**3+(1-f)**3))
            assert (top <= f) == (2*m <= n)
            count += 1
    return count


def coordinate_controls():
    # The alternating eight translations equal the projection which
    # multiplies all-odd frequencies by eight. A function missing one
    # argument has zero alternating difference on every rectangular cell.
    count = 0
    for n in (4, 6, 8, 10):
        side = range(n)
        cells = list(product(side, repeat=3))
        unit = (0, 0, 0)

        def perturbation(x):
            a, b, c = [int(y == 0) for y in x]
            return 1 - a*b - a*c - b*c

        def physical(x):
            return 2*int(x == unit)

        def coarse(x):
            return physical(x) + perturbation(x)

        assert min(coarse(x) for x in cells) == 0
        assert coarse(unit) == 0 < physical(unit)

        def residual(x):
            return int(x[1] == x[2] == 0)

        # Signed cancellation on arbitrary offsets, including the
        # positive coarse example with the wrong diagonal mass.
        for x in cells:
            signs = list(product((0, 1), repeat=3))
            for f in (perturbation, residual):
                for gap in (1, n//2):
                    assert sum((-1)**sum(v)*f(tuple((a+gap*b) % n
                        for a, b in zip(x, v))) for v in signs) == 0
                    count += 1
        for width in range(1, n//2+1):
            cube = list(product(range(width), repeat=3))
            assert F(sum(map(residual, cube)), sum(map(residual, cells))) == F(width, n)
            count += 1
    return count


def grids():
    # Two descriptions of the same limiting representation.
    # Singular coefficient equals 1 at first-axis displacement zero.
    # A 3D product average has squared norm 1/M on this summand.
    count = 0
    for L in (3, 5, 7, 9):
        for J in (1, 2, 3):
            M = L**J
            assert sum(F(1, M*M) for _ in range(M)) == F(1, M)
            # Coarse projection of the fine uniform angular measure.
            for n in (3, 4, 7):
                bins = [0]*n
                for j in range(n*M):
                    bins[j % n] += 1
                assert bins == [M]*n
                count += 1
    return count


def polynomial():
    # Remove the scalar and the shift phase before exact arithmetic.
    # q(2*theta)^n has only even frequencies. Its squared modulus times
    # cos(theta) has only odd ones. The coefficient norm is bounded by
    # the stated unmodulated norm.
    count = 0
    for k in (3, 9, 17, 32):
        for n in range(1, 8):
            m = k*n
            w = [comb(2*m, m+i) for i in range(-m, m+1)]
            assert sum(w) == 4**m
            for j in range(-2*m, 2*m+1):
                # Vandermonde for the packet times its adjoint.
                actual = sum(w[i]*w[i+j] for i in range(len(w)) if 0 <= i+j < len(w))
                assert actual == comb(4*m, 2*m+j)
                assert (2*j-1) % 2 == (2*j+1) % 2 == 1
                count += 1
    return count


def trigonometry():
    count = 0
    lam = 1/sqrt(3)
    for k in (17, 32, 60, 256):
        for t in (0.001, 0.01, 0.05):
            assert t+1/k < 1/8
            alpha = lam*t
            phi = alpha+2*atan(lam/k)
            den = cos((alpha-phi)/2)

            def lq(x):
                return lam*alpha + 2*k*log(cos((x-phi)/2)/den)

            assert isclose(3*lq(alpha), t, rel_tol=1e-12)
            assert 3*lq(phi) <= t+1/k+2e-13
            for j in range(-500, 501):
                x = j/1000
                assert lq(x) <= lam*x-k*(x-alpha)**2/4+5e-13
                count += 1
            for n in (1, 3, 5):
                m = k*n
                w = [comb(2*m, m) / 4**m]
                for i in range(m):
                    w.append(w[-1] * (m-i) / (m+i+1))
                for j in range(-8, 9):
                    theta = j*pi/16
                    direct = (cos((2*theta-phi)/2)/den)**(2*m)*exp(n*lam*alpha)
                    normalized = exp(n*lam*alpha)/den**(2*m)
                    actual = w[0] + 2*sum(w[i]*cos(i*(2*theta-phi)) for i in range(1, m+1))
                    assert abs(direct-normalized*actual) < 2e-12
                    count += 1
    return count


def normalized():
    # A tiny slower atom is invisible over a finite length, but its
    # eventual ratio is larger. Taking an initial ratio as an upper bound
    # would incorrectly exclude the endpoint.
    b, r, tiny = F(1, 2), F(3, 4), F(1, 2**50)

    def moments(n):
        return r**n+b**n+tiny

    ratios = [moments(n+1)/moments(n) for n in range(400)]
    assert all(x < y for x, y in zip(ratios, ratios[1:]))
    assert max(ratios[:80]) < F(751, 1000)
    assert ratios[-1] > 1 - F(1, 10**30)
    return len(ratios)



def gaussian_schur():
    cases = 0
    # Child-to-parent noise variance and fine-to-parent cross covariance.
    for L, kappa in product((3, 5, 7, 11), (F(1, 2), F(3), F(11, 5))):
        fine = kappa*L**2
        assert fine / L**4 + kappa*(1-F(1,L**2)) == kappa
        assert fine / L**4 == kappa / L**2
        cases += 1
    # Independent exact entries of the rank-one pole cancellation.
    for D, u, v, y, a0, b, h in product((F(1,3),F(1,10**18),F(7,4)),
            (F(2,3),F(5)), (F(-1),F(3,8)), (F(7),F(-3,4)),
            (F(4),F(2,3)), (F(-2),F(1,4)), (F(4,7),F(1,9))):
        e = F(2,5)
        U, V, W, Y = e*u*u, e*u*v, e*u*y, e*v*y
        A, B, Bp = U/D+a0, V/D+b, W/D+h
        assert B/A == (V+D*b)/(U+D*a0)
        lhs = Y/D - B*Bp/A
        rhs = (Y*a0 - V*h - b*W - D*b*h)/(U+D*a0)
        assert lhs == rhs
        cases += 1
    return cases


def periodic_offset():
    # These dimensionless symbol tests check the saddle and thermal
    # factors only. They do not estimate any Wilson observable.
    k, t, h = 32, 0.04, 2.0
    lam = 1/sqrt(3)
    alpha = lam*t
    phi = alpha + 2*atan(lam/k)
    den = cos((alpha-phi)/2)

    def maximum(mass):
        # By permutation symmetry and strict concavity the maximizer is
        # (r,r,r)/sqrt(3). Use independent ternary search for a check.
        def objective(r):
            x = r*lam
            lq = t + 6*k*log(cos((x-phi)/2)/den)
            return 2*(lq-sqrt(r*r+4*h*h*mass*mass))

        low, high = t, phi/lam
        for _ in range(100):
            r = (low+high)/2
            rhs = r/sqrt(r*r+4*h*h*mass*mass)
            y = (phi-r*lam)/2
            lhs = sqrt(3)*k*sin(y)/cos(y)
            if lhs > rhs:
                low = r
            else:
                high = r
        radius = (low+high)/2
        low, high = 0, 0.4
        for _ in range(96):
            a = (2*low+high)/3
            b = (low+2*high)/3
            if objective(a)>objective(b):
                high = b
            else:
                low = a
        assert abs(objective((low+high)/2)-objective(radius))<2e-12
        return radius/(2*h), exp(objective(radius))

    def ratio(mass, D):
        u, r = maximum(mass)
        w = sqrt(u*u+mass*mass)
        def weights(d):
            value = sum((mass*mass-s*t*w*w-u*u)**2*
                        exp(-d*w*((s<0)+(t<0))) for s,t in product((-1,1),repeat=2))
            expected = 4*u**4*(1+exp(-2*d*w)) + 8*mass**4*exp(-d*w)
            assert isclose(value,expected,rel_tol=1e-12)
            return value
        return r*weights(D-4*h)/weights(D), r

    for D in (224, 288, 384):
        lo, hi = 0.0, 0.01
        assert ratio(lo,D)[0]>1>ratio(hi,D)[0]
        for _ in range(64):
            mid = (lo+hi)/2
            if ratio(mid,D)[0]>1:
                lo = mid
            else:
                hi = mid
        mass = (lo+hi)/2
        apparent, true = ratio(mass,D)
        assert 0 < mass < 0.01
        assert abs(apparent-1)<5e-12 and 0.9<true<1
        assert abs(ratio(mass,10000)[0]-true)<1e-13
        print("D=%d M=%.10g periodic=%.12g infinite=%.12g" % (D,mass,apparent,true))
    return 3

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for check in (cube_lp, coordinate_controls, grids, polynomial, normalized, gaussian_schur, trigonometry, periodic_offset):
        print(check.__name__, check(), "numeric" if check in (trigonometry, periodic_offset) else "exact")

