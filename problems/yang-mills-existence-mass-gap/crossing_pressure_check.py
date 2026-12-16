"""Finite transfer checks for Temporal arcs and transverse information.

All probability identities use rational arithmetic. Entropies are evaluated
separately using logarithms. These controls are independent of any choice
of continuum trajectory.
"""
from fractions import Fraction as F
from itertools import product
from math import fsum, log, prod

BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))
QUADS = tuple(product(BITS, repeat=4))


def transfer(u, v, rho):
    """Symmetric positive transfer with a possibly nonconstant Perron vector."""
    e = (u, v)
    proj = {(i, j): F(e[i]*e[j], u*u + v*v) for i, j in PAIRS}

    def k(length, i, j):
        p = proj[i, j]
        return p + rho**length * ((i == j) - p)

    return k, lambda length: 1 + rho**length


def divergence(p, q):
    return fsum(float(x)*log(x/q[i]) for i, x in p.items())


def marginal(p, *positions):
    out = {}
    for key, v in p.items():
        subkey = tuple(key[i] for i in positions)
        out[subkey] = out.get(subkey, 0) + v
    return out


def tc(p):
    n = len(next(iter(p)))
    components = [marginal(p, i) for i in range(n)]
    reference = {key: prod(components[i][x,] for i, x in enumerate(key))
                 for key in p}
    return divergence(p, reference)


def arc_tests():
    checked = failures = 0
    for u, v in [(1, 1), (1, 2), (4, 3), (7, 1)]:
        for rho in [F(1, 4), F(2, 3), F(4, 5), F(19, 20)]:
            k, w = transfer(u, v, rho)
            for t in range(2, 21):
                for h in range(1, t//2+1):
                    m = 2*h
                    p = {(i, j): k(h, i, j)*k(t-h, i, j)/w(t)
                         for i, j in PAIRS}
                    q = {(i, j): k(h, i, j)**2/w(m) for i, j in PAIRS}
                    assert sum(p.values()) == sum(q.values()) == 1
                    assert sum(p[i]**2/q[i] for i in PAIRS) == w(m)*w(2*t-m)/w(t)**2
                    assert w(2*t-m) <= w(t)
                    info = tc(p)
                    improved = 2*log(w(t))-log(w(2*t-m))
                    assert info >= improved-1.e-12
                    assert improved >= log(w(t))-1.e-12
                    # Replacing the tangent-type gain by the earlier trace
                    # would in general be too strong.
                    failures += info < log(w(2*h))-1.e-6
                    checked += 1
    assert failures > 100
    return checked, failures


def extension_tests():
    checked = changed = 0
    for u, v, rho in [(1, 1, F(1, 4)), (3, 5, F(3, 4)),
                      (2, 1, F(7, 8)), (4, 1, F(1, 2))]:
        k, w = transfer(u, v, rho)
        # Original cyclic order A, G_1, B, G_0. A and B have different laws.
        mu = {x: prod(k(1, x[i-1], x[i]) for i in range(4))/w(4) for x in QUADS}
        assert sum(mu.values()) == 1
        for d in range(4):
            unscaled = {(a, h, b, g): p*(1+d*(a+2*b+3*a*b+4*h*a+5*h*g))
                        for (a, h, b, g), p in mu.items()}
            norm = sum(unscaled.values())
            q = {x: p/norm for x, p in unscaled.items()}
            gpair = marginal(q, 1, 3)
            a_g, b_g = marginal(q, 0, 1, 3), marginal(q, 2, 1, 3)
            # Markovization across the two conditioning strips.
            q1 = {(a, h, b, g): a_g[a, h, g]*b_g[b, h, g]/gpair[h, g]
                  for a, h, b, g in QUADS}
            assert sum(q1.values()) == 1
            assert marginal(q1, 0, 1, 3) == a_g and marginal(q1, 2, 1, 3) == b_g
            div = divergence(q, mu)
            assert divergence(q1, mu) <= div+1.e-12
            ab = marginal(q1, 0, 2)
            if d:
                assert q != q1 and marginal(ab, 0) != marginal(ab, 1)
                changed += 1
            ab_ref = marginal(mu, 0, 2)
            dab = divergence(ab, ab_ref)
            # Separate bridge costs with original locations distinguished.
            gapcost = 0.
            for pos in [1, 3]:
                abc = marginal(q1, 0, 2, pos)
                def bridge(a, b, x):
                    return k(1, a, x)*k(1, x, b)/k(2, a, b)
                bridged = {(a, b, x): ab[a, b]*bridge(a, b, x) for a, b, x in abc}
                assert sum(bridged.values()) == 1
                gapcost += divergence(abc, bridged)
            assert gapcost+dab <= divergence(q1, mu)+1.e-12
            for j in range(1, 5):
                large = {}
                for seq in product(BITS, repeat=2*j):
                    large[seq] = sum(gpair[h, g]*prod(
                        (a_g if i % 2 == 0 else b_g)[x, h, g]/gpair[h, g]
                        for i, x in enumerate(seq)) for h, g in PAIRS)
                assert sum(large.values()) == 1
                for i in range(0, 2*j, 2):
                    assert marginal(large, i, i-1) == ab
                    assert marginal(large, i, i+1) == ab
                reference = {z: prod(k(2, z[i-1], x) for i, x in enumerate(z))
                             /w(4*j) for z in large}
                assert sum(reference.values()) == 1
                strip_cost = divergence(large, reference)
                claimed = tc(large)+j*(dab-tc(ab)-log(w(4)))+log(w(4*j))
                assert abs(strip_cost-claimed) < 2.e-12
                delta = log(w(1)/w(4))
                upper = 2*j*div+(2*j-1)*(3*delta+2*div)
                assert strip_cost+j*gapcost <= upper+2.e-12
                checked += 1
    return checked, changed


def profile_tests():
    checked = counter = 0
    for k in range(2, 21):
        for j in range(2, 20):
            t = F(1, j)
            x = k*t
            def f(y):
                return max(x+y-2*x*y, -x*y)
            for i in range(1, 18):
                m = t*i/17
                assert f(m)+f(2*t-m) == 2*f(t)
                checked += 1
                # When x>2 the two-way comparison can fail at ratio one.
                if x > 2 and m < (x-2)/(x-1):
                    assert f(m)+f(2-m) > 2*f(1)
                    counter += 1
    assert counter > 0
    return checked, counter


if __name__ == "__main__":
    total, rejected = arc_tests()
    print(f"{total} exact second moments and thermal bounds, "
          f"{rejected} failures of the stronger early-trace bound")
    total, changed = extension_tests()
    print(f"{total} alternating extensions, {changed} genuinely "
          "changed asymmetric Markovizations")
    total, rejected = profile_tests()
    print(f"{total} affine cancellations, {rejected} unit-ratio obstructions")
