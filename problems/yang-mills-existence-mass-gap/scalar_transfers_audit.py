#!/usr/bin/env python3
"""Independent checks of scalar-transfers.tex packet 4237f3d059a9.

Run with python3 -B scalar_transfers_audit.py. No imports from the paper's
checker and no output files. Numerical examples supplement the arguments in
scalar-review.md. They do not certify any limit.
"""
from cmath import exp as cexp
from decimal import Decimal as D, localcontext
from functools import lru_cache
from itertools import product
from math import (asin, asinh, ceil, cos, exp, expm1, fsum, hypot, log, pi,
                  sin, sinh, sqrt, tanh)


def near(a, b, rtol=3e-11, atol=1e-14):
    assert abs(a - b) <= atol + rtol * max(abs(a), abs(b)), (a, b)


def temporal_column(n, h, mass2):
    """Solve the Euclidean source equation by elimination on the half-cycle."""
    if mass2 == 0:
        # Fix K_0=0. Its additive constant drops out of the temporal differences.
        return [-h * j * (n-j) / (2*n) for j in range(n)]
    end = n // 2
    diag = [2 + h*h*mass2] * (end+1)
    rhs = [h] + [0.] * end
    diag[-1] -= n % 2
    for j in range(1, end + 1):
        mult = (2 if j == end and n % 2 == 0 else 1) / diag[j-1]
        diag[j] -= mult * (2 if j == 1 else 1)
        rhs[j] += mult * rhs[j-1]
    rhs[-1] /= diag[-1]
    for j in reversed(range(end)):
        rhs[j] = (rhs[j] + (2 if j == 0 else 1)*rhs[j+1]) / diag[j]
    return [rhs[min(j, n-j)] for j in range(n)]


def periodic_check(n, m):
    h, lag = .1, 14  # t=9h, rho=h, s=-4h. Both 37 and 38 exceed 4t/h.
    p = n*h
    modes = range(-(n//2), n-n//2)
    def fold(i):
        return (i+n//2) % n - n//2
    lap = {i: (2*sin(pi*i/n)/h)**2 for i in modes}
    deriv = {i: sin(2*pi*i/n)/h if 2*abs(i) != n else 0. for i in modes}

    @lru_cache(None)
    def column(sym):
        mass2 = m*m + fsum(lap[-i] for i in sym)
        return mass2, temporal_column(n, h, mass2)

    blocks, atoms = {}, {}
    variance = 0.
    near_contact = away = 0.
    for k in product(modes, repeat=3):
        mu2, f = column(tuple(sorted(map(abs, k))))
        d = deriv[k[0]]
        variance += d*d*f[0] / p**3
        time = (f[lag-2] - 2*f[lag] + f[lag+2]) / (4*h*h)
        mix = -1j*d*(f[lag+1] - f[lag-1]) / (2*h)
        space = d*d*f[lag]
        blocks[k] = (time/p**3, mix/p**3, space/p**3)
        if mu2 == 0:
            near(time/p**3, p**-4)
            atoms[k] = [(1., 0., p**-4)]
        else:
            e = 2*asinh(h*sqrt(mu2)/2)/h
            a = sinh(h*e)/h
            weight = 1 / (2*p**3*a*(-expm1(-p*e)))
            if m:
                near_contact += weight*a*a*exp(-h*e/10)
                away += weight*a*a*exp(-lag*h*e)
            # k labels the measured spatial frequency. The return arc has
            # physical momentum -k at this frequency.
            atoms[k] = [(a, d, weight*exp(-lag*h*e)),
                        (a, -d, weight*exp(-(p-lag*h)*e))]
        for value, projection in zip(blocks[k], (
                sum(w*a*a for a, b, w in atoms[k]),
                1j*sum(w*a*b for a, b, w in atoms[k]),
                sum(w*b*b for a, b, w in atoms[k]))):
            near(value, projection, atol=3e-28, rtol=2e-11)

    def inverse(x):
        out = [0j, 0j, 0j]
        for k, row in blocks.items():
            z = cexp(-2j*pi*sum(i*j for i, j in zip(k, x))/n)
            for j in range(3):
                out[j] += row[j]*z
        assert all(abs(u.imag) < 1e-14 for u in out)
        return tuple(u.real for u in out)

    t0, mixed0, s0 = inverse((0, 0, 0))
    near(mixed0, 0)
    assert min(t0, s0) > 0
    a, b = t0/variance, s0/variance
    exact = (2/pi)**2*asin(a)*asin(b)
    leading = (2/pi)**2*a*b
    assert 0 < exact-leading <= (a*a+b*b)**2
    t, mixed, s = inverse((2, -1, 1))
    assert mixed > 0 and mixed**2 > .01*abs(t*s)
    if not m:
        assert (p**-4)/t0 > .01
    else:
        # Deliberately violate the fixed-delta order in the tilt bound.
        # The odd Hermite series has radius one in each diagonal argument.
        assert near_contact > variance > away > 0
        print(f"temporal positive tilt / v at delta=h/10 {near_contact/variance:.7g}"
              f"  at delta=14h {away/variance:.7g}")

    # A full three-dimensional mode near the edge receives folded input.
    target = (n//2-1, 2, -1)
    direct = mixed_term = positive = aliased = 0.
    for k, (u, v, _) in blocks.items():
        raw = tuple(i-j for i, j in zip(target, k))
        q = tuple(map(fold, raw))
        _, w, z = blocks[q]
        direct += u*z
        mixed_term -= (v*w).real
        val = sum(.5*wk*wq*(ak*dq+aq*dk)**2
                  for ak, dk, wk in atoms[k] for aq, dq, wq in atoms[q])
        positive += val
        if q != raw:
            aliased += val
    near(direct+mixed_term, positive, atol=0, rtol=5e-11)
    assert abs(mixed_term) > .01*positive and aliased > .01*positive
    print(f"N={n} m={m} B={exact:.9g} mixed/direct at x=(2,-1,1) "
          f"{-mixed**2/(t*s):.8f}  folded fraction {aliased/positive:.8f}")


def coefficient_check():
    # Use radial momenta in both integrals, including the incoming Gaussian.
    m, g, t = 1., 1.5, .7
    def midpoint(func, width, n=2048):
        return width/n * fsum(func((i+.5)*width/n) for i in range(n))
    def outer(r):
        e = hypot(m, r)
        u = e-m
        return m*r**4/(12*e)*exp(-2*t*u-2*g*g/(u*(g-u)))
    gaussian = midpoint(lambda r: r*r*exp(-r*r/(2*m)), 12)
    coeff = gaussian*midpoint(outer, sqrt(g*(2*m+g))) / (2*pi*pi)**2
    near(coeff, 3.9621803808e-8, rtol=2e-11, atol=0.)
    # Shell counts are coefficients of the cube of a single Jacobi series.
    # Base 2**32 prevents carries even at the largest radius tested here.
    def scaled(p, cut):
        de = 2*pi/p
        bound = ceil(sqrt((m+cut/p+g)**2-m*m)/de)
        assert (2*bound+1)**3 < 2**32
        series = 1 + sum(2 << (32*i*i) for i in range(1, bound+1))
        cube = series**3
        table = []
        for i in range(bound**2+1):
            count = (cube >> (32*i)) & 0xffffffff
            if count:
                s = i*de*de
                e = sqrt(s+m*m)
                table.append((e, s, count/(-expm1(-p*e))))
        terms = []
        for i, (ek, k2, nk) in enumerate(table):
            if p*(ek-m) > cut:
                break
            right = 0.
            for eq, q2, nq in table[i+1:]:
                u = eq-ek
                if u >= g:
                    break
                amp = (ek*q2/eq+eq*k2/ek)/12
                right += nq*amp*exp(-2*t*u-2*g*g/(u*(g-u)))
            terms.append(nk*exp(-p*(ek-m))*right)
        return fsum(terms)/p**4.5/coeff
    results = [scaled(p, 30) for p in (24, 48, 96, 192)]
    for value, rounded in zip(results, (1.61626, 1.27340, 1.12888, 1.06258)):
        near(value, rounded, atol=5e-6)
    drift = abs(scaled(96, 36)-results[2])
    assert drift < 4e-9
    print(f"M_t C={coeff:.12g} ratios", *(f"{v:.8f}" for v in results),
          f"cutoff change {drift:.3g}")


def boost_check():
    # Direct mass-shell feasibility at given input energy with prescribed
    # transverse momentum. Bisection avoids assuming the minimizing frame.
    with localcontext() as ctx:
        ctx.prec = 105
        length = D("1.25")
        checks = 0
        for m, u in product((D(0), D(".25"), D("1.1")),
                            (D(".001"), D("3.125"), D("1e16"))):
            r = (u*u+length**2).sqrt()
            predicted = (r*(1+4*m*m/length**2).sqrt()-u)/2
            assert predicted >= m-D("1e-75")
            for transverse in (D(0), D(".125"), D(5)):
                def feasible(energy):
                    return ((energy**2-m*m-transverse**2)*r*r >=
                            (energy*u-length**2/2)**2)
                lo, hi = D(0), D(1)
                while not feasible(hi):
                    hi *= 2
                for _ in range(280):
                    mid = (lo+hi)/2
                    if feasible(mid):
                        hi = mid
                    else:
                        lo = mid
                if transverse:
                    assert hi > predicted
                else:
                    assert abs(hi/predicted-1) < D("1e-58")
                checks += 1
            if m == 0 and u == D("1e16"):
                assert abs(4*u*predicted/length**2-1) < D("1e-30")
        print("boost feasibility checks", checks, "up to u=1e16")


def massless_check():
    # Incoming direction tends to antipodal, with a nonzero first component.
    # The invariant and the polarization are computed without cancellation.
    b, c, tilt = 1., 2., 2.5
    costs = []
    for p in (2**20, 2**28, 2**36, 2**44):
        delta = p**(-1/8)
        eta = (b+delta)/sqrt(2*tilt*(1+cos(delta)))
        xi = eta*tilt
        def grid(x):
            return (2*pi/p)*round(x*p/(2*pi))
        kx = grid(xi*sin(delta)/sqrt(p))
        ky = grid(-xi*cos(delta)/sqrt(p))
        qy = grid(eta*sqrt(p))
        v, u = hypot(kx, ky), qy-hypot(kx, ky)
        L2 = 2*qy*(v-ky)
        assert b*b < L2 < c*c
        amp = qy*kx*kx/(4*v)
        assert amp > 0
        cost = (p*v+tilt*u+2*sqrt(u)+2/u+2/((L2-b*b)*(c*c-L2))
                + 6*log(p)-log(amp)+log(-expm1(-p*v))+log(-expm1(-p*qy)))
        costs.append(cost/sqrt(p))
    assert all(x > y > b*sqrt(tilt) for x, y in zip(costs, costs[1:]))
    assert costs[-1]/(b*sqrt(tilt)) < 1.03
    print("massless costs", *(f"{x:.7f}" for x in costs),
          f"lower constant {b*sqrt(tilt):.7f}")


def omega(h, m, k):
    return 2*asinh(hypot(h*m/2, *(sin(h*v/2) for v in k)))/h


def leakage_check():
    # This energy is in an open positive-positive box where f_g is zero.
    # Evaluate the truncated generating series using its differential
    # equation. A finite polynomial need not kill the same box.
    h, rho, degree, g = .01, .2, 8, 1.25
    u = omega(h, 1., (.2,)) + omega(h, 1., (.35,))
    assert u > 2 > g
    factor = -4j*rho*expm1(-h*u)/(pi*h)
    coeffs = [1., factor]
    for j in range(1, degree):
        coeffs.append((factor*coeffs[j]+(j-1)*coeffs[j-1])/(j+1))
    def sample(n):
        width = rho*log(degree+1)/pi
        result = 0.
        for i in range(n):
            v = width*(i+.5)/n
            w = tanh(pi*v/(4*rho))
            polynomial = sum(c*w**j for j, c in enumerate(coeffs))
            hat = 0j
            for j in range(n):
                z = g*(j+.5)/n
                hat += cexp(-1j*v*z-g*g/(z*(g-z)))
            result += (hat*polynomial).real
        return result*g*width/(n*n*pi)
    leak = sample(512)
    near(leak, sample(256), rtol=1e-6)
    assert leak > 1e-5
    print(f"positive-positive energy {u:.7g} exact f_g=0  degree-8 value {leak:.8g}")


def edge_check():
    m = 1.25
    for scale in (4, 64):
        rates = []
        for j in (10, 14, 18):
            h = 2.**(-j)
            p = scale/h**2
            q = 2*pi/p*round(h**1.5*p/(2*pi))
            e = omega(h, m, (0,)) + omega(h, m, (q,))
            assert m < e < 2*m and q > 0
            rates.append(2*(2*m)**2/(p*e*(2*m-e)))
        target = 48/(scale*m*m)
        near(rates[-1], target, rtol=.0003)
        assert (rates[-1] > m) == (scale == 4)
        print(f"edge P h^2={scale} costs", *(f"{x:.7g}" for x in rates),
              f"target {target:.7g} competing thermal rate {m}")


def split_check():
    # Optimize directly with the unexpanded dispersion, varying each split.
    m, b = 1., 1.
    ystar = 1/(3+sqrt(9+3*b*b/m**2))
    for direction in ((1.,0.,0.), (.6,.8,0.), (1/sqrt(3),)*3):
        c = (1+sum(v**4 for v in direction))/12
        target = ((b*b+m*m/ystar)/(c*(1-3*ystar)))**.25
        found = []
        for h in (1/64, 1/512, 1/4096):
            lo, hi = 1., 6.
            for _ in range(48):
                r = (hi+lo)/2
                def energy(x):
                    return sum(omega(h, m, [v*frac*r/sqrt(h) for v in direction])
                               for frac in (x, 1-x))
                left, right = 0., .5
                for _ in range(41):
                    x, z = (2*left+right)/3, (left+2*right)/3
                    if energy(x) < energy(z):
                        right = z
                    else:
                        left = x
                x = (left+right)/2
                u = energy(x)
                if (r/sqrt(h)-u)*(r/sqrt(h)+u) > b*b:
                    hi = r
                else:
                    lo = r
            found.append(r)
        near(found[-1], target, rtol=3e-5)
        near(x*(1-x), ystar, rtol=3e-4)
        print(f"dispersion C={c:.7g} scaled onsets", *(f"{v:.8f}" for v in found),
              f"target {target:.8f}  last x={x:.6f}")
    # Exhaust every unordered partition of 36, with no degree cut.
    def partitions(total, cap):
        if not total:
            yield ()
        for part in range(1, min(cap, total)+1):
            for rest in partitions(total-part, part):
                yield (part,)+rest
    best = {}
    seen = 0
    for parts in partitions(36, 35):
        degree = len(parts)
        fourth = (b*b+m*m*fsum(36/i for i in parts))/fsum((i/36)**3 for i in parts)
        best[degree] = min(fourth, best.get(degree, float("inf")))
        seen += 1
    assert seen == 17976 and all(best[j+1] > best[j] for j in range(2, 36))
    print(f"{seen} partitions, minimum increases at every degree from 2 to 36")


if __name__ == "__main__":
    periodic_check(37, 0.)
    periodic_check(38, .9)
    coefficient_check()
    boost_check()
    massless_check()
    leakage_check()
    edge_check()
    split_check()
    print("Independent scalar checks passed.")
