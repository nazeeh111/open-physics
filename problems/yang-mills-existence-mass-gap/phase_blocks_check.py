#!/usr/bin/env python3
"""Exact finite checks for phase-blocks.tex, using Python's standard library.

The tests distinguish invariant conditioning from the ordinary unweighted
tower, finite-depth reflection estimates from mixed-depth localization, and
all-orders replication from any fixed list. They do not verify an infinite
Wilson trajectory, an external result, or the mass gap.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb

SIGNS = (-1, 1)


def mean(values):
    values = tuple(values)
    return sum(values, Q(0)) / len(values)


def replicated_bound():
    """A rare component is not bounded by the first nineteen tests."""
    tiny = Q(1, 2**20)
    a, b, c = Q(1, 8), Q(1, 4), Q(1, 2)
    moments = [(1 - tiny) * a**m + tiny * c**m for m in range(1, 31)]
    assert all(moments[m-1] <= b**m for m in range(1, 20))
    assert moments[20] > b**21
    assert c > b
    return len(moments)


def residual_bound():
    """Coarse observations Y and a hidden invariant sign S.

    The fine datum has local residual (2+S) eps_x. It is centered under
    every hidden tilt. Adding S itself leaves the unweighted tower true
    but destroys the pair estimate and the selected tower.
    """
    cases = 0
    for m in range(1, 7):
        samples = tuple(product(SIGNS, repeat=m))
        for Y in samples:
            # A nonlocal function of the entire cyclic coarse window.
            B = tuple(Q(sum((j+1)*Y[(i+j) % m] for j in range(m)),
                        m*(m+1)//2) for i in range(m))
            for S in SIGNS:
                shift = [sum((2+S)*eps[i]*B[i] for i in range(m)) / m
                         for eps in samples]
                assert mean(shift) == 0
                energy = mean(d*d for d in shift)
                assert energy == Q((2+S)**2, m*m)*sum(x*x for x in B)
                assert energy <= Q(9, m)
                cases += 1
            # Discriminator for the failure of the naive implication.
            assert mean(S + (2+S)*eps[0] for S in SIGNS for eps in samples) == 0
            if m > 1:
                assert mean((S + (2+S)*eps[0])*(S + (2+S)*eps[1])
                            for S in SIGNS for eps in samples) == 1
            assert mean(1 + 3*eps[0] for eps in samples) == 1
    return cases


def reflected_pair():
    """Finite reflected laws on two halves, with different raw labels.

    Each half independently conditional on a shared sign. A coarse bit
    is read per half. Its full conditional moments may use both bits.
    """
    count = 0
    for tau in (Q(1, 3), Q(1, 7), Q(1, 21)):
        def half(hidden):
            return {(y, z): (1 + tau * hidden * y)
                    * (1 + (tau*hidden + Q(y, 4))*z) / 4
                    for y, z in product(SIGNS, repeat=2)}

        halves = {s: half(s) for s in SIGNS}
        assert all(sum(d.values()) == 1 for d in halves.values())
        pairs = tuple(product(halves[1], repeat=2))
        law = {(u, v): mean(halves[s][u] * halves[s][v] for s in SIGNS)
               for u, v in pairs}
        assert sum(law.values()) == 1

        def refl(f, g):
            return sum(law[u, v] * f[v, u] * g[u, v] for u, v in pairs)

        def cond(f, key):
            prob, num = {}, {}
            for uv in pairs:
                j = key(*uv)
                prob[j] = prob.get(j, Q(0)) + law[uv]
                num[j] = num.get(j, Q(0)) + law[uv] * f[uv]
            return {uv: num[key(*uv)] / prob[key(*uv)] for uv in pairs}

        def minus(f, g):
            return {uv: f[uv] - g[uv] for uv in pairs}

        residuals = []
        for a, b in product((-3, 1, 7), (-2, 1, 5)):
            X = {(u, v): Q(a*u[0] + b*u[1]) for u, v in pairs}
            F = cond(X, lambda u, v: (u[0], v[0]))
            P = cond(F, lambda u, v: u[0])
            diff = minus(X, P)
            err = minus(F, P)
            assert refl(diff, diff) == refl(X, X) - refl(F, F) + refl(err, err)
            assert refl(diff, diff) >= 0
            assert any(F[u, v] != P[u, v] for u, v in pairs)
            residuals.append(diff)
        for f, g in product(residuals, repeat=2):
            assert refl(f, g)**2 <= refl(f, f) * refl(g, g)
            count += 1
    return count


def markers():
    """Reflected majority tests with tiny target phase probability."""
    def majority(m, p):
        return sum(comb(m, j)*p**j*(1-p)**(m-j) for j in range(m//2+1, m+1))

    p = Q(1, 2**31)
    previous = Q(0)
    for m in range(1, 164, 2):
        pos = majority(m, Q(3, 4))
        neg = majority(m, Q(1, 4))
        weight = p * pos**2 + (1 - p) * neg**2
        posterior = p * pos**2 / weight
        assert previous < posterior < 1
        previous = posterior
        # Reflected product approximation from one-half L2 error.
        err2 = p*(1 - pos**2) + (1-p)*neg**2
        assert err2 <= 4 * (p*(1-pos) + (1-p)*neg)
    assert 1 - posterior < Q(1, 10**11)
    return 82


def sign_series():
    """All signs in a three-mode truncated spectral comparison."""
    order = 7
    modes = (Q(13, 16), -Q(7, 8), Q(63, 64))
    # Growth factors for the angular compensator, chosen inside the cone.
    u = (Q(6, 5), Q(9, 8), Q(65, 64))
    gamma = Q(3, 2)
    assert all(Q(4, 5) < abs(t) < 1 for t in modes)
    assert all(0 < abs(t) * v < 1 for t, v in zip(modes, u))
    vectors = [tuple(Q(((l+1)*(k+2)) % 13 - 6, 5**l) for k in range(3))
               for l in range(order)]
    w = tuple(sum(v[k] / t**(l+2) for l, v in enumerate(vectors))
              for k, t in enumerate(modes))
    family = [tuple(sum(e * gamma**(l+2) * v[k]
                        for l, (v, e) in enumerate(zip(vectors, signs)))
                    for k in range(3))
              for signs in product(SIGNS, repeat=order)]
    cost = sum((Q(5, 4)/gamma)**(2*(l+2)) for l in range(order))
    sums = [Q(0)] * len(family)
    for n in range(1, 24):
        def energy(f):
            return sum((x*(t*v)**n)**2 for x, t, v in zip(f, modes, u))
        arr = list(map(energy, family))
        assert energy(w) <= cost * mean(arr)
        sums = [s + x for s, x in zip(sums, arr)]
        level = mean(sums)
        assert mean(s*s for s in sums) <= 3*level**2
        assert 12 * sum(2*s >= level for s in sums) >= len(sums)
    return len(family) * 23


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are active.")
    for name, test in (("replicate", replicated_bound),
                       ("conditional residual", residual_bound),
                       ("reflected Gram", reflected_pair),
                       ("positive marks", markers),
                       ("sign and spectral", sign_series)):
        print(f"{name}: {test()} exact cases")

