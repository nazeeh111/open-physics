"""Finite and numerical controls for shell-transmission.tex. Python standard library."""
from cmath import exp as cexp
from fractions import Fraction as Q
from itertools import permutations, product
from math import exp, fsum, lcm, pi, sqrt
from collections import defaultdict


def event_ratio(law, n, floor):
    least = Q(1)
    total = lcm(floor.denominator, *(w.denominator for w in law.values()))
    weights = [(i, j, int(total*w)) for (i, j), w in law.items()]
    low = int(total*floor)
    for a, b in product(range(2**n), repeat=2):
        p = d = 0
        for i, j, w in weights:
            x, y = (a >> i) & 1, (b >> j) & 1
            p += w*(x+y)
            d += w*(x ^ y)
        if low <= p <= total:
            least = min(least, Q(d, p))
    return least


def coarea():
    # Test theta^2 <= 1-c^2 exactly, both signs of c, no event cut off.
    vals = [-3, -1, 1, 3]
    count = 0
    for perm in permutations(range(4)):
        for sharp in [Q(0), Q(1, 5), Q(1, 2), Q(99, 100), Q(1)]:
            law = {(i, j): (1-sharp)/16 + sharp*(perm[i] == j)/4
                   for i, j in product(range(4), repeat=2)}
            theta = event_ratio(law, 4, Q(1, 4))
            c = sum(w*vals[i]*vals[j] for (i, j), w in law.items())/5
            assert theta**2 <= 1-c**2
            count += 1
    # Sparsely shared bit: the unrestricted test has zero disagreement.
    # A floor can discard all of the relevant variance.
    delta = Q(1, 1000)
    law = {(0, 0): 1-delta, (1, 1): delta}
    assert event_ratio(law, 2, delta) == 0
    assert event_ratio(law, 2, 3*delta) == 1
    print("Two-sign inequalities and rare-bit control", count)


def martingale(shortcut):
    # Six binary variables with positive joint density. End coupling
    # gives a deliberately non-Markov control.
    n = 6
    w = {}
    for bits in product((-1, 1), repeat=n):
        q = Q(1)
        for i in range(n-1):
            q *= 8 + (i+1)*bits[i]*bits[i+1]
        w[bits] = q * (11 + shortcut*bits[0]*bits[-1])
    z = sum(w.values())
    w = {b: p/z for b, p in w.items()}

    def proj(f, ids):
        key = lambda b: tuple(b[i] for i in ids)
        mass, total = defaultdict(Q), defaultdict(Q)
        for b, p in w.items():
            mass[key(b)] += p
            total[key(b)] += p*f[b]
        return {b: total[key(b)]/mass[key(b)] for b in w}

    def dot(f, g):
        return sum(w[b]*f[b]*g[b] for b in w)

    a, x = [{b: b[i] for b in w} for i in (0, n-1)]
    m = [proj(a, range(j, n)) for j in range(n)]
    s = [proj(a, [j]) for j in range(n)]
    g = [None]*(n-1) + [x]
    for j in reversed(range(n-1)):
        g[j] = proj(g[j+1], [j])
    if shortcut:
        assert m[2] != s[2]
        assert g[2] != proj(x, [2])
    else:
        assert m == s
        assert all(g[j] == proj(x, [j]) for j in range(n))
    for j in range(n):
        for k in range(j+1, n):
            assert dot(m[j], m[k]) == dot(m[k], m[k])
            lhs = sum(w[b]*max(abs(m[i][b]-m[k][b]) for i in range(j, k+1))**2
                      for b in w)
            assert lhs <= 4*(dot(m[j], m[j])-dot(m[k], m[k]))
    print("Projection and maximal bounds checked, endpoint coupling", shortcut)


def gaussian():
    # Compare one-dimensional grid weights to the complete image sum.
    for a, t, eta, k in product([0.25, 0.5, 1.0], [1, 4], [0.15, 2.0], [0.2, 2.3]):
        for p in (-6.1, -pi/a, 0, 1.7, k, k + 2*pi/a):
            grid = sum(cexp(-a*a*n*n/(4*eta*t)+1j*(p-k)*a*n)
                       for n in range(-180, 181))*a/sqrt(4*pi*eta*t)
            full = fsum(exp(-eta*t*(p-k+2*pi*n/a)**2) for n in range(-12, 13))
            assert abs(grid-full) < 1.e-12
            if p == k + 2*pi/a:
                assert abs(grid-exp(-eta*t*(p-k)**2)) > 0.99
    print("Poisson images and aliasing checked")


def profile(m, p, eta, s):
    lo, hi = p, p + 1/(2*eta)
    for _ in range(70):
        u = (lo+hi)/2
        deriv = (1-s)*u/sqrt(u**2+m**2)-1+2*eta*(u-p)
        if deriv > 0:
            hi = u
        else:
            lo = u
    e = sqrt(u**2+m**2)
    return (1-s)*e-u+eta*(u-p)**2, e


def optimizer():
    for m, p, eta in product([0., 0.125, 3.], [0.5, 4.], [0.25, 2.]):
        w = p + 1/(4*eta)
        first = profile(m, p, eta, 0.)[0]
        assert abs(profile(m, p, eta, 1.)[0]+w) < 1.e-12
        n = 2048
        estimates = []
        for i in range(n):
            s = (i+0.5)/n
            gamma, e = profile(m, p, eta, s)
            excess = e-p-s/(2*eta)
            assert excess > 0 if m > 0 else abs(excess) < 1.e-12
            estimates.append(excess/n)
        assert abs(fsum(estimates)-first) < 1.e-6
    print("Momentum minimizers and integrated density checked")


def heat_comparison():
    for t in (20, 40, 80, 256, 1024):
        for h in (1, t//2, t):
            l = h//16
            energies = [(0.9/t, 0.7/t, float(t)**(-8)), (0.3, 0.15, 1.)]
            bound, pairing = 0., 0.
            for e, p, weight in energies:
                mom = abs(sum(cexp(1j*p*i) for i in range(-l, l+1))/(2*l+1))**2
                bound += exp(-(4*t+16)*e)*mom*weight
                pairing += sum(exp(-(3*t+10+j)*e) for j in range(l+1))*mom*weight/(l+1)
            assert pairing >= bound >= exp(-6.)*t**(-8)
            assert pairing/sqrt(bound) >= sqrt(bound)*(1-1.e-13)
    print("Common spatial weights and ordered heat lengths checked")


if __name__ == "__main__":
    coarea()
    martingale(0)
    martingale(1)
    gaussian()
    optimizer()
    heat_comparison()
