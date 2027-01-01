"""Exact finite checks for the common depolarizing-mixture comparison.

The factor order is input A, retained system F, environment register E.
Integer matrix units and rational entries suffice. A separate test encodes
complex observables by their real and imaginary parts on a doubled register.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
try:
    from flagged import anticommutator, combine, multiply, tensor
finally:
    sys.path.pop(0)


def identity(d):
    return {(i, i): 1 for i in range(d)}


def star(a):
    return {(j, i): v for (i, j), v in a.items()}


def pairing(a, b):
    return sum((v*b.get(ij, 0) for ij, v in a.items()), Q(0))


def trace_factor(a, width, first):
    """Unnormalized partial trace. The second factor has size width."""
    out = {}
    for (i, j), v in a.items():
        p, r = divmod(i, width)
        q, s = divmod(j, width)
        if first:
            p, r, q, s = r, p, s, q
        if r == s:
            out[p, q] = out.get((p, q), 0) + v
    return {ij: v for ij, v in out.items() if v}


def Z(a, d, f):
    return tensor(identity(d), combine((Q(1, d), trace_factor(a, f, True))), f)


def bell(d, f):
    """Normalized Bell projector on AE with the identity on F."""
    return {((i*f+r)*d+i, (j*f+r)*d+j): Q(1, d)
            for i, j, r in product(range(d), range(d), range(f))}


def inverse_square(P, size, n, t):
    s, D = 1-t, 1+(n-1)*t
    I = identity(size)
    R2 = combine((s, I), (n*t, P))
    inv = combine((1/s, I), (-n*t/(s*D), P))
    assert multiply(R2, inv) == I
    return R2, inv


def lift(d, f, t, triples):
    """Test both moments in (MG), with optional side-observable subtraction."""
    n, s, D = d*d, 1-t, 1+(d*d-1)*t
    alpha = (n-1)*t*t/(s*D)
    c = s*Q(n-2, d)/((n-1)*t)
    P = bell(d, f)
    R2, inv = inverse_square(P, n*f, n, t)

    def E(a):
        return combine((Q(1, d), trace_factor(a, d, False)))

    rows = []
    for x, y, side in triples:
        assert not Z(y, d, f) and Z(side, d, f) == side
        Ay = tensor(y, identity(d), d)
        U = combine((d, anticommutator(P, Ay)), (-Q(2, d), Ay))
        # T = R (G - side) R. A side observable commutes with R.
        T = combine((1, tensor(x, identity(d), d)), (s, U),
                    (-1, multiply(R2, tensor(side, identity(d), d))))
        mean = combine((1, x), (-1, side))
        assert E(T) == mean
        rows.append((mean, combine((1, x), (-c, y)), y, T, multiply(inv, T)))

    # Ordered products retain the mixed terms even for noncommuting inputs.
    for i, j in product(range(len(rows)), repeat=2):
        a, b, y, T, _ = rows[i]
        a2, b2, y2, _, V = rows[j]
        yy = multiply(star(y), y2)
        target = combine((1, multiply(star(a), a2)), (alpha, multiply(star(b), b2)),
                         (s, Z(yy, d, f)), (-s/(n-1), yy))
        assert E(multiply(star(T), V)) == target, (d, f, t, i, j)
    return len(rows)**2


def lift_checks(d):
    # Basis for the independent variables x and traceless y.
    units = [{(i, j): 1} for i, j in product(range(d), repeat=2)]
    basis = [(x, {}, {}) for x in units]
    basis += [({}, {(i, j): 1}, {}) for i, j in product(range(d), repeat=2) if i != j]
    basis += [({}, {(0, 0): 1, (i, i): -1}, {}) for i in range(1, d)]
    assert len(basis) == 2*d*d-1
    count = sum(lift(d, 1, t, basis) for t in (Q(1, 9), Q(1199, 1200)))

    # A complex two-level reference. Realify a+ib as [[a,-b],[b,a]]
    # on the last binary index. Transposition then implements the adjoint.
    X = {(0, 1): 1, (1, 0): 1}
    J = {(0, 1): -1, (1, 0): 1}
    diag = {(0, 0): 1, (1, 1): -1}
    fx, fy, fz = (tensor(X, identity(2), 2), tensor(J, J, 2),
                  tensor(diag, identity(2), 2))
    x = combine((1, tensor({(0, 0): 1}, fy, 4)), (1, tensor(X, fz, 4)))
    y = combine((1, tensor(X, fy, 4)), (1, tensor(diag, fx, 4)))
    side = tensor(identity(d), fz, 4)
    assert all(star(a) == a for a in (x, y, side))
    assert multiply(x, y) != multiply(y, x)
    assert multiply(y, side) != multiply(side, y)
    return count + lift(d, 4, Q(3, 5), [(x, y, {}), (x, y, side), (y, {}, side)])


def profile(d, t, z):
    """The scalar function f_t. None denotes the limit at infinity."""
    if t in (0, 1):
        return 1-2*t
    n, L = d*d, Q(d*d-2, d)
    s, h = 1-t, 1+(n-2)*t
    terms = 1/h if z is None else z/(h*z+s*L**2) + 1/(h+s*z)
    return 1-(n-1)*t*t*terms


def eigen_score(rho, X):
    """Find the Sylvester eigenvalue from an entry and check every entry."""
    if not X:
        return Q(0)
    ij = next(iter(X))
    mu = Q(anticommutator(rho, X)[ij], X[ij])
    assert mu > 0
    Y = combine((1/mu, X))
    assert anticommutator(rho, Y) == X
    return pairing(X, Y)


def environment(d, k, t, a, b, S, T, P):
    """Solve in H = R G R coordinates and verify the full Sylvester system."""
    if t == 1:
        # R is singular. The complementary perturbation is d P T P = 0.
        assert not multiply(P, multiply(T, P))
        return Q(0)
    n, s, D = d*d, 1-t, 1+(d*d-1)*t
    _, inv = inverse_square(P, d**3, n, t)
    ratio = n*t/(s+k*D)
    p = s/(a+b+ratio*(1-k*k)/d)
    H = combine((p, T), (ratio*p, anticommutator(P, T)))

    def sylvester(h):
        return combine((1, multiply(S, multiply(h, inv))),
                       (1, multiply(inv, multiply(h, S))))

    assert sylvester(H) == T, (d, k, t)
    herm = combine((1, H), (1, star(H)))
    tangent = combine((1, T), (1, star(T)))
    assert sylvester(herm) == tangent
    score = pairing(T, H)/d
    assert pairing(tangent, herm)/d == 2*score
    # A diagonal error is invisible to this pairing. The matrix test catches it.
    bad = combine((1, H), (1, {(0, 0): 1}))
    assert pairing(T, bad)/d == score and sylvester(bad) != T
    return score


def witness(d, m, k, times):
    """Use the same rho and X throughout a list of multipliers."""
    n, l = d*d, d-m
    a, b, e = m+k*l, l+k*m, 1-k*k
    I = identity(d)
    u = [i*d+i for i in range(m)]
    v = [i*d+i for i in range(m, d)]
    # The unnormalized X removes sqrt(m*l). Every score scales by m*l.
    X = {(i, j): 1 for i, j in product(u, v)}
    Y = combine((1, X), (1, star(X)))
    bg = {(i, i): k*(b if i < m else a) for i in range(d)}
    rho = combine((1, tensor(I, bg, d)), (e, {(i, j): 1 for w in (u, v)
                                               for i, j in product(w, repeat=2)}))
    assert min(a, b, *bg.values()) > 0
    assert multiply(rho, X) == combine((a, X))
    assert multiply(X, rho) == combine((b, X))
    for tangent in (X, Y):
        assert not trace_factor(tangent, d, True)
        assert not trace_factor(tangent, d, False)
    JA = eigen_score(rho, X)
    assert JA == m*l/(a+b) and eigen_score(rho, Y) == 2*JA

    # Centering and the K-eigenvalue equation for the Hermitian direction.
    z = (n-2)*(1+(n-1)*k)/n
    zr = Z(rho, d, d)
    rhoy = anticommutator(rho, Y)
    assert not trace_factor(rhoy, d, True)
    assert combine((n-1, anticommutator(zr, Y))) == combine((1+z, rhoy))
    S, T, P = tensor(rho, I, d), tensor(X, I, d), bell(d, d)
    result = {}
    for t in times:
        s, D, h = 1-t, 1+(n-1)*t, 1+(n-2)*t
        B = combine((t, rho), (s, zr))
        JB = eigen_score(B, combine((t, X)))
        assert eigen_score(B, combine((t, Y))) == 2*JB
        JM = environment(d, k, t, a, b, S, T, P)
        assert JB/JA == t*t/(t+s*(2+(n-2)*k)/n)
        assert JM/JA == s*(1+t+k*D)/(1+k*h)
        result[t] = (JM-JB)/JA
        assert result[t] == profile(d, t, z) == profile(d, t, Q(n-2, d)**2/z)
    return result


def mixture_example(scores):
    law = {Q(1, 9): Q(20, 39), Q(1199, 1200): Q(19, 39)}
    assert sum(law.values()) == 1
    for k in (Q(1, 4), Q(1), Q(2), None):
        values = {t: profile(3, t, None) for t in law} if k is None else scores[k]
        gap = sum(p*values[t] for t, p in law.items())
        if k == 2:
            assert gap == Q(-21507528529217, 173743554825453600) < 0
        else:
            assert gap > 0
        print(f"d=3 mixture kappa={k if k is not None else 'infinity'} gap={gap}")


def main():
    for d in (2, 3, 4):
        pairs = lift_checks(d)
        times = sorted({Q(0), Q(d-2, d*d-2), Q(1, 9), Q(1, 2), Q(d+2, 2*(d+1)),
                        Q(4, 5), Q(1199, 1200), Q(1)})
        scores = {}
        for k in (Q(1, d+1), Q(1, 2), Q(1), Q(2), Q(2**5), Q(2**16)):
            scores[k] = witness(d, 1, k, times)
            for m in range(2, d):
                assert witness(d, m, k, times) == scores[k]
        cases = (d-1)*len(scores)*len(times)
        print(f"d={d} ordered lift pairs={pairs} witness cases={cases}")
        if d == 3:
            mixture_example(scores)
    print("Mixture moments, common witnesses, Sylvester equations and controls passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
