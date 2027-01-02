"""Exact geometric ranges for the comparison on an arbitrary exposed set."""

import sys
from fractions import Fraction as F
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify as cert

c = cert.c


@cache
def unit(d):
    return {c.idx(k): c.multi(k) for k in c.exps(d)}


def patch(X, J, N, q):
    # Compare dot products at the elevated Jacobian degree. In the first
    # test the direction is fixed, so its original degree suffices.
    dx = c.combine(zip(N, J))
    delta = min(F(dx[k] ** 2, 4 * sum(j.get(k, 0) ** 2 for j in J)) for k in unit(10))
    assert all(dx[k] > 0 for k in unit(10))
    r = max(F(sum(h.get(k, 0) ** 2 for h in X), (m * q) ** 2) for k, m in unit(6).items())
    T = [c.prod(z, unit(6)) for z in J]
    Y = c.pair(X, J)
    assert all(Y[k] > 0 for k in unit(16))
    rho = min(F(Y[k] ** 2, q**2 * sum(h.get(k, 0) ** 2 for h in T)) for k in unit(16))
    return r, rho, delta


def verify():
    p, n, q, entries = c.build(cert.GRADE)
    fixed, shift = c.fix(p, n, q, entries)
    assert shift == cert.SHIFT and p == n == 6
    r12 = 0
    data = {4: [], 5: [], 6: []}
    parts = c.split(p, n)
    for (z, m, B, Q), (_, _, old) in zip(fixed, entries):
        N = z[1]
        d = c.dot(N, N)
        assert (z[0] in c.O[:2]) == (d == 5)
        for k, part in enumerate(parts):
            if k:
                B, Q = old, q
            X, J = c.geom(p, [B[t] for t in part])
            Y = [c.combine([(-1, x), (a * Q // 2, unit(p))]) for x, a in zip(X, N)]
            data[d].append(patch(Y, J, N, Q))
            if d == 5:
                r12 = max(r12, patch(X, J, N, Q)[0])
            else:
                data[d].append(patch(X, J, N, Q))
    print("12-side radius ceiling x 10^6", -((-cert.root_bounds(r12)[1]) * 10**6 // 1))
    assert r12 < F(".707") ** 2
    b = F(".708")
    k0, k1 = F(".881"), F(".882")
    G = F(".0424")
    for d, L in data.items():
        r, h, s = zip(*L)
        R = cert.root_bounds(max(r))[1]
        H = cert.root_bounds(min(h))[0]
        S = cert.root_bounds(min(s))[0]
        print("Doubled distance squared", d, "14-side patches", len(L))
        print(
            "Radius upper, support and normal separation lower x 10^6",
            -((-R) * 10**6 // 1),
            H * 10**6 // 1,
            S * 10**6 // 1,
            flush=True,
        )
        assert H >= F(".5")
        # Upper bound on the absolute adjustment to the angular flux.
        if d == 4:
            assert min(s) == max(s) == 1
            assert R <= b and H == F(".5")
            delta = (1 - k0) / 2
            assert k1 * R + (1 - k1) * R <= b
        elif d == 5:
            assert R < F(".725") and H >= F(".532") and S > F("1.111")
            assert k1**2 * d / 4 < 1
            delta = 1 - k0 * S
            assert R * (k1 + delta / H) < b
        else:
            assert R < F(".725") and H >= F(".597") and S > F("1.207")
            assert k0 * S > 1
            delta = (k1 * cert.root_bounds(F(d, 4))[1] - 1) / 2
            assert R * max(k1, delta / H) < b
        assert delta >= 0 and delta * R**3 / H < G
    B = 4 * G
    assert (k1 / 2 + B) ** 2 + (2 * B) ** 2 < b**2
    assert k1 * F(".707") < b
    print("Angular flux below 0.0424, exact-jump field norm at most 0.708")
    return data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    verify()
