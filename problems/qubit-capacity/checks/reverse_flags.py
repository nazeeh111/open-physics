"""Exact finite tests of the reverse flagged channel lift and its defect.

The two observables Y and H vary independently. All ordered pairs of
matrix units in their direct sum test the polarized identity, including
the mixed terms. The basis is real, so adjoints here are transposes.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

# Isolated Python omits the script directory from the import path.
sys.path.insert(0, str(Path(__file__).resolve().parent))
try:
    from flagged import anticommutator, combine, multiply, tensor
finally:
    sys.path.pop(0)


def star(a):
    return {(j, i): z for (i, j), z in a.items()}


def check(d, t):
    t = F(t)
    n = d*d
    switch = F(d-2, n-2)
    t0 = F(d+2, 2*(d+1))
    assert d >= 2 and 0 <= t <= t0
    s, D, h = 1-t, 1+(n-1)*t, 1+(n-2)*t
    lam = min(h, s*(n-2)/d)
    W = n*lam/(n-2)
    U = t-2*W/n
    gamma = 1-2*(n-1)*t**2/(h+lam)
    ell = 1-gamma*h/(s*D)
    q = (h+lam)/((n-1)*t) if t else F(0)
    c = s*(1-W**2/(n*s**2))
    assert ell == (n-1)*t**2*(h-lam)/(s*D*(h+lam))
    assert 0 <= gamma <= 1 and (gamma == 0) == (t == t0)
    assert (gamma == 1) == (t == 0)
    assert (ell == 0 if t <= switch else ell > 0)
    assert (c == 0 if t >= switch else c > 0)

    units = list(product(range(d), repeat=2))
    I = {(i, i): 1 for i in range(d)}
    II = tensor(I, I, d)
    P = {(i*d+i, j*d+j): F(1, d) for i, j in units}
    R2 = combine((s, II), (n*t, P))
    Rinv2 = combine((1/s, II), (1/D-1/s, P))
    assert multiply(R2, Rinv2) == II

    def tau(a):
        return F(sum(a.get(ii, 0) for ii in I), d)

    def B(a):
        return combine((t, a), (s*tau(a), I))

    def E(a):
        """Normalized partial trace over the added factor."""
        out = {}
        for (i, j), z in a.items():
            if i % d == j % d:
                ij = (i//d, j//d)
                out[ij] = out.get(ij, 0) + F(z, d)
        return {ij: z for ij, z in out.items() if z}

    assert E(R2) == I
    basis = {}
    for i, j in units:
        basis["Y", i, j] = {(i, j): 1}, {}
        basis["H", i, j] = {}, {(i, j): 1}

    z, y, delta, T, V = {}, {}, {}, {}, {}
    for a, (Y, H) in basis.items():
        z[a] = tau(Y)
        y[a] = combine((1, Y), (-z[a], I))
        x = combine((1, H), (-z[a], I))
        delta[a] = combine((1, x), (-q, y[a]))
        Ay = tensor(y[a], I, d)
        L = combine((U, Ay), (W, anticommutator(P, Ay)))
        # T = R F R, V = R^{-2} T. No square roots enter the products.
        T[a] = combine((z[a], R2), (gamma, tensor(x, I, d)), (1, L))
        V[a] = multiply(Rinv2, T[a])
        assert combine((1, E(T[a])), (gamma*z[a], I)) == combine(
            (1, B(Y)), (gamma, H)), a

    for a, b in product(basis, repeat=2):
        Y, H = basis[a]
        Y2, H2 = basis[b]
        # Gamma(F_a^* F_b) = E(T_a^* R^{-2} T_b).
        raw = combine((1, B(multiply(star(Y), Y2))),
                      (gamma, multiply(star(H), H2)), (-gamma*z[a]*z[b], I))
        moment = E(multiply(star(T[a]), V[b]))
        yy = multiply(star(y[a]), y[b])
        defect = combine((gamma*ell, multiply(star(delta[a]), delta[b])),
                         (c*tau(yy), I), (-c/(n-1), yy))
        assert combine((1, raw), (-1, moment)) == defect, (d, t, a, b)
        if a == b == ("Y", 0, 1):
            # Negative control. Shift the environmental observable by I.
            bad = combine((1, T[a]), (1, R2))
            wrong = E(multiply(star(bad), multiply(Rinv2, bad)))
            assert combine((1, raw), (-1, wrong)) != defect
    print(f"d={d} t={t} pairs={len(basis)**2} gamma={gamma} ell={ell} c={c}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for dim in (2, 3, 4):
        transition = F(dim-2, dim**2-2)
        endpoint = F(dim+2, 2*(dim+1))
        # At d = 2 the first branch consists of t = 0 alone.
        for value in sorted({F(0), transition/2, transition,
                             (transition+endpoint)/2, F(1, 2), endpoint}):
            check(dim, value)
    print("Reverse lift, polarized defect, branch signs and controls passed.")
