"""Independent finite checks for the fixed-frequency referee report.

Run with python3 -I -B. No files, numerical libraries or project controls are used.
These checks do not test the existence of a QFT or a Wilson decay estimate.
"""

from bisect import bisect_left
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations_with_replacement


def rank(rows):
    a = [list(map(Q, row)) for row in rows]
    pivot = 0
    for c in range(len(a[0])):
        k = next((i for i in range(pivot, len(a)) if a[i][c]), None)
        if k is None:
            continue
        a[pivot], a[k] = a[k], a[pivot]
        lead = [x / a[pivot][c] for x in a[pivot]]
        for j in range(pivot + 1, len(a)):
            a[j] = [x - a[j][c] * y for x, y in zip(a[j], lead)]
        pivot += 1
    return pivot


def frame_check():
    tensor = list(combinations_with_replacement(range(4), 2))
    basis = [[int(i == j) for i in range(4)] for j in range(4)]

    def row(x, y):
        return [x[i] * y[j] + (i != j) * x[j] * y[i] for i, j in tensor]

    rows = [row(basis[0], e) for e in basis[1:]]
    for axis in range(1, 4):
        # A rational boost, followed by reading each mixed component.
        b = [e.copy() for e in basis]
        b[0][0] = b[axis][axis] = Q(5, 3)
        b[0][axis] = b[axis][0] = Q(4, 3)
        rows.extend(row(b[0], e) for e in b[1:])
    metric = [0 if i != j else 1 if i == 0 else -1 for i, j in tensor]
    assert all(sum(x * y for x, y in zip(r, metric)) == 0 for r in rows)
    assert rank(rows) == 9
    assert rank(rows + [row([1, 2, 0, 0], basis[0])]) == 10
    print("Mixed tensor contractions have rank 9, with conservation 10")


def kernel_check():
    # x = sigma/E^2. Square the nonnegative kernels to avoid radicals.
    # Divide 12*pi^2*w_J by E^5 and 4*pi^2*w_D by E^7, per unit of F^2.
    for i in range(1025):
        x = Q(i, 1024)
        j0_sq = (1 - x)**3 / 9
        j2_sq = (1 - x)**3 * (Q(1, 3) + x / 2)**2
        d2_sq = x**2 * (1 - x)**5 / 4
        assert 0 <= j0_sq <= j2_sq <= 1 and 0 <= d2_sq <= Q(1, 4)
        if x <= Q(1, 4):
            assert j0_sq >= Q(3, 16)**2
    # The null coefficient in J is one. Smear, momentum, and choice of axis
    # cost 1/4, 3/4, 1/3 respectively. This is a bound for pi^2*|Q|^2.
    assert Q(3, 16) / 12 / 4 * Q(3, 4) / 3 == Q(1, 1024)
    print("Positive atom kernels and charge floor verified at 1025 mass ratios")


def vacuum_cost_check():
    # Atoms of sigma^-2 d rho_2, with sigma the square of a dyadic mass.
    # For the regular h=1 example every octave with r>=B costs order one.
    for j in (5, 13, 31, 67, 129):
        b = Q(1, 2**j)
        s = Q(1, 16)
        atoms = [(Q(1, 4**i), Q(3, 8 * 4**i)) for i in range(1, j + 17)]
        assert all(2 * sum(w for x, w in atoms if x <= y) <= y
                   for y, _ in atoms)
        y2 = sum(x * w / (x + b*b)**2 for x, w in atoms)
        assert Q(3, 32)*j <= y2 <= j
        # Add atoms exactly on the small, large, and excluded boundaries.
        atoms += [(b*b, Q(3)), (100*s*s, Q(13)), (101*s*s, Q(10000))]
        included = [(x, w) for x, w in atoms if x <= 100*s*s]
        y2 = sum(x * w / (x + b*b)**2 for x, w in included)
        small = sum(w for x, w in included if x <= b*b)
        total = small
        cost = small / (4*b*b)
        u = b
        while u < 10*s:
            mass = sum(w for x, w in included if u*u < x <= 4*u*u)
            total += mass
            cost += mass / (u*u)
            u *= 2
        assert total == sum(w for _, w in included)
        assert y2 <= cost
    print("Y partitions include both endpoints and exhibit growth at h=1")


def exponent_check():
    n = 0
    for k in range(1, 100):
        gamma = Q(k, 100)
        eta = (1 + gamma) / 4
        eps = (1 - 2*eta) / (2 * (3 + eta))
        assert 0 < gamma < 2*eta < 1
        for h in [Q(m, 20) for m in range(21)] + [eps / 2]:
            charge = 4*eta + (1 + eta)*(h + eps)
            cost1 = eta*(7 + 2*h - 2*eps) - 5*eta
            cost2 = eta*(3 + h - eps) + h - 1 - eps
            assert cost1 - cost2 == (1 - eta)*(1 - h + eps) > 0
            ratio = 1 + (1 - eta)*(1 - eps) + cost2 - charge
            assert ratio == 1 - 2*eta - (3 + eta)*eps > 0
            for zeta in (1 + eta, 1 + eta / 3, 2):
                loss = ratio + (1 + eta - zeta)*(h + eps)
                assert loss == 1 - 2*eta + (1 + eta - zeta)*h - (2 + zeta)*eps
            n += 1
    print(f"Both costs and the cancellation verified on {n} exponent triples")


def orbit_check():
    n = 0
    for j in (8, 24, 48, 120):
        b = Q(1, 2**j)
        s = Q(1, 2**(j // 4))
        for u in (Q(0), b*b*s*s / 7, b*b*s*s):
            for x in (b, 2*b, s, 2*s, s*s/b, 2*s*s/b):
                # Frame with k=(0,0,0,B), parametrized by p^0-p_z=x.
                e0, z0 = (x + u/x) / 2, (u/x - x) / 2
                v = e0**2 - (z0+b)**2
                a = (v - u + b*b) / 2
                z = b*e0
                assert 0 <= v <= 2*s*s and b*b/4 <= a <= s*s
                assert z*z == a*a + b*b*u
                for r in (Q(1, 2), Q(1), Q(2), Q(4)):
                    # r=R+tau, hence R, tau and the boost are rational.
                    tau, R = (r - b*b/r) / 2, (r + b*b/r) / 2
                    energy = (R*e0 + tau*z0) / b
                    pz = (tau*e0 + R*z0) / b
                    assert energy == (R*z - tau*a) / (b*b) == a/r + R*u/(z+a)
                    assert energy**2 - pz**2 == u
                    assert (energy+tau)**2 - (pz+R)**2 == v
                    assert b*b/(2*r) <= energy <= 10*s*s
                    if u == v == 0:
                        assert energy == b*b/(2*r)
                    # Move transversely first, keeping the original k fixed.
                    for c, sh in ((Q(5, 3), Q(4, 3)), (Q(13, 5), Q(12, 5))):
                        higher = (R*c*e0 + tau*z0) / b
                        assert higher > energy
                        assert b*b*higher**2 + 2*tau*a*higher - a*a - R*R*u == (R*sh*e0)**2
                    n += 1
    print(f"Lorentz formulas and strict transverse cost verified on {n} exact orbits")


def asymptotic_check():
    # Equal invariant masses, tau=1. B/s -> 0 alone need not give R/tau -> 1.
    with localcontext() as ctx:
        ctx.prec = 60
        for b, s, target in ((Decimal("1e-16"), Decimal("1e-4"), Decimal(1)),
                             (Decimal(1), Decimal("1e12"), Decimal(2).sqrt())):
            R = (1 + b*b).sqrt()
            a = b*b/2
            z = (a*a + b*b*s*s).sqrt()
            ratio = (R*s*s / (z+a)) / (s/b)
            assert abs(ratio - target) < Decimal("1e-11")
    print("The equal-mass example requires B -> 0 for its stated coefficient")


def local_scale_check():
    # Deterministic tests of the optional sliding-window argument.
    # The test profiles D(t)=-log_2(F(2^-t)/M) are left-continuous.
    for eta in (Q(1, 5), Q(1, 3), Q(2, 5)):
        eps = (1 - 2*eta) / (2 * (3 + eta))
        delta = eps / 4
        A = 4 * (1 + eta) / eta
        n = int((1 + delta)/delta) + 1
        stops = [100 * A**i for i in range(n + 2)]
        for base, jumps in ((Q(0), []), (Q(1), []),
                            (Q(1, 4), [u*Q(3, 2) for u in stops[::3]]),
                            (Q(0), [u for u in stops if u < stops[-1]])):
            def profile(t):
                k = bisect_left(jumps, t)
                return max(base*t, jumps[k-1] if k else 0)

            records = []
            for left, right in zip(stops, stops[1:]):
                candidates = [left, right] + [r for r in jumps if left < r < right]
                records.append(min((profile(r)/r, r) for r in candidates))
            j = next(i for i in range(1, len(records))
                     if records[i][0] <= records[i-1][0] + delta)
            h = min(Q(1), records[j][0], records[j-1][0])
            star = records[j][1]
            for ratio in (1-delta, 1-delta/2, Q(1)):
                x = ratio*star / (1+eta)
                low, high = eta*x / 2, (1+eta)*x
                assert stops[j-1] <= low <= high <= stops[j+1]
                assert profile(high) <= (h + eps)*high
                assert all(profile(t) >= h*t for t in [low, high] + jumps if low <= t <= high)
    print("Local power selection verified on regular and jump profiles")


def lacunary_check():
    # F(r)^2=r^2 plus atomic masses B_(i-1)^2 on B_i. Check the exact
    # scalar obstruction at visited scales using a finite truncation.
    depths = [2, 8, 96, 1024, 4096]
    radii = [Q(1, 2**n) for n in depths]
    atoms = list(zip(radii[1:], radii))

    def f2(r):
        return r*r + sum(w*w for x, w in atoms if x <= r)

    for i in range(2, len(radii)-1):
        b, prev = radii[i], radii[i-1]
        for den in (4, 8):
            s = Q(1, 2**(depths[i]//den))
            d = b*s
            assert 2*b < s < prev and radii[i+1] <= d < b
            y2 = sum((x*w)**2 / (2*(x*x+b*b)**2) for x, w in atoms if x <= 10*s)
            assert f2(s) >= prev**2 and b*b <= f2(d) <= 3*b*b
            assert y2 >= prev**2 / (8*b*b)
            ratio_sq = (b/s)**4 * f2(s) * y2 / f2(d)
            assert ratio_sq >= (prev/s)**4 / 24
    print("Lacunary positive measure defeats the all-scale scalar estimate")


def thermal_check():
    for p in (40, 64, 128, 256):
        r, t = 2, 5
        w, v0 = 2*r, p//2 - 2*r
        for u in range(1, v0):
            theta = Q(u, v0)
            assert (1-theta)*Q(w, p) + theta/2 == Q(w+u, p)
        # z=exp(-energy) before a common trace normalization.
        weights = [Q(1), Q(1, 2), Q(1, 5)]
        norm = sum(z**p for z in weights)
        for zi, zj in combinations_with_replacement(reversed(weights), 2):
            if zi == zj:
                continue
            pair = zi**(2*t)*zj**(p-2*t)/norm
            padded = (zi*zj)**(2*r)/norm
            assert (zj/zi)**(2*(t-r))*pair == padded*zj**(2*v0)
            assert padded*zi**(2*v0) < padded*zj**(2*v0)
    # A flat multiplier contributes 2/B^2 to -log W. Dividing by P
    # before fixing B can create an entirely artificial unit rate.
    for j in (5, 15, 35, 65):
        b = Q(1, 2**j)
        rate = b*b
        p = 2 / (b*b)
        assert (rate*p + 2/(b*b))/p == 1 + rate
        assert (rate*p*p + 2/(b*b))/(p*p) == rate + 1/p
    print("Heat acts on the input. A moving flat multiplier can fake a unit rate")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for check in (frame_check, kernel_check, vacuum_cost_check, exponent_check,
                  orbit_check, asymptotic_check, local_scale_check, lacunary_check,
                  thermal_check):
        check()
    print("All finite fixed-frequency audit checks passed")
