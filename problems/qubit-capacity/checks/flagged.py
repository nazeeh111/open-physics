"""Exact finite tests of the flagged depolarizing channel identities.

Sparse matrices have computational-basis entries indexed by (row, column).
We use D U D and D^{-1} U D so every calculation is rational. The tests
cover all ordered matrix-unit pairs at the printed dimensions and parameters.
"""
from fractions import Fraction as F
from itertools import product


def combine(*terms):
    out = {}
    for c, a in terms:
        for ij, z in a.items():
            out[ij] = out.get(ij, 0) + c*z
    return {ij: z for ij, z in out.items() if z}


def multiply(a, b):
    rows = {}
    for (j, k), y in b.items():
        rows.setdefault(j, []).append((k, y))
    out = {}
    for (i, j), x in a.items():
        for k, y in rows.get(j, ()):
            out[i, k] = out.get((i, k), 0) + x*y
    return {ij: z for ij, z in out.items() if z}


def anticommutator(a, b):
    return combine((1, multiply(a, b)), (1, multiply(b, a)))


def tensor(a, b, d):
    """Kronecker product with a d-by-d right factor."""
    return {(i*d+k, j*d+l): x*y for (i, j), x in a.items()
            for (k, l), y in b.items()}


def first_factor(a, images, d):
    """Apply a map specified on matrix units, leaving register F alone."""
    out = {}
    for (i, j), z in a.items():
        p, f = divmod(i, d)
        q, h = divmod(j, d)
        for (r, s), y in images[p, q].items():
            ij = (r*d+f, s*d+h)
            out[ij] = out.get(ij, 0) + z*y
    return {ij: z for ij, z in out.items() if z}


def check(d, t):
    t0 = F(d+2, 2*(d+1))
    assert d >= 2 and t0 <= t < 1
    u = (1-t)/d**2
    s = t+u
    k = 1+(d+2)*(1-t)/(d*(d+1)*t)
    r = 2*t/k-1
    g = k-F(1, d+1)
    assert g == 1-F(2, d)+(d+2)/(d*(d+1)*t)
    x = 1-r*k/s
    omega = 1-s*x**2-(1-s)-r*k**2
    assert omega >= 0

    units = {ij: {ij: 1} for ij in product(range(d), repeat=2)}
    I = {(i, i): 1 for i in range(d)}
    II = tensor(I, I, d)
    P = {(i*d+i, j*d+j): F(1, d) for i, j in units}
    Q = combine((1, II), (-1, P))
    D2 = combine((s, P), (u, Q))

    def tau(z):
        return F(sum(z.get(ii, 0) for ii in I), d)

    def B(z):
        return combine((t, z), ((1-t)*tau(z), I))

    def contract(a):
        """d times the partial trace over the second environmental factor."""
        out = {}
        for (i, j), z in a.items():
            if i % d == j % d:
                ij = (i//d, j//d)
                out[ij] = out.get(ij, 0) + d*z
        return {ij: z for ij, z in out.items() if z}

    assert contract(D2) == I
    T, V, M = {}, {}, {}
    for ij, z in units.items():
        Lz = tensor(z, I, d)
        plq = multiply(P, multiply(Lz, Q))
        qlp = multiply(Q, multiply(Lz, P))
        qblock = combine((g, multiply(Q, multiply(Lz, Q))),
                         ((1-g)*tau(z), Q))
        # b = sqrt(u/s) (g+d). In T = D U D both off-diagonal
        # blocks carry u(g+d). In V = D^{-1} U D they differ.
        T[ij] = combine((s*x*tau(z), P), (u*(g+d), plq),
                        (u*(g+d), qlp), (u, qblock))
        V[ij] = combine((x*tau(z), P), (u*(g+d)/s, plq),
                        (g+d, qlp), (1, qblock))
        assert multiply(D2, V[ij]) == T[ij], ij
        # M here is D^{-1} M(z) D. Similarity preserves products.
        M[ij] = combine((d, multiply(Lz, D2)))
        assert combine((1, contract(T[ij])), (r*k, z)) == B(z), ij

    for ij, ab in product(units, repeat=2):
        z, y = units[ij], units[ab]
        zy = multiply(z, y)
        # T(z) V(y) = D U(z) U(y) D, with the indicated order.
        moment = contract(multiply(T[ij], V[ab]))
        rhs = combine((1, B(zy)), (-omega*tau(z)*tau(y), I))
        assert combine((1, moment), (r*k**2, zy)) == rhs, (ij, ab)
        if (ij, ab) == ((0, 1), (1, 0)):
            # Negative control. Reverse only the environmental product.
            wrong = contract(multiply(T[ab], V[ij]))
            assert combine((1, wrong), (r*k**2, zy)) != rhs

    # a = |00>, v = sum_{i>0} |ii>. Neither v nor X is normalized.
    v = [i*d+i for i in range(1, d)]
    X = {(0, i): 1 for i in v}
    vv = {(i, j): 1 for i, j in product(v, repeat=2)}
    H = combine((2, II), (d-2, tensor(I, units[0, 0], d)),
                (d+2, {(0, 0): 1}), (d+2, vv))
    L = (d+1)*(d+2)
    receiver = {ij: B(z) for ij, z in units.items()}
    assert anticommutator(H, combine((k, X))) == combine((k*L, X))
    assert anticommutator(first_factor(H, receiver, d), X) == combine(
        (k*L, first_factor(X, receiver, d)))
    assert anticommutator(first_factor(H, M, d), first_factor(X, V, d)) == combine(
        (k*L, first_factor(X, M, d)))

    h = 1-2*(d+1)*(1-t)/d
    lower, upper = r/(1+r), h/(1+h)
    if t == t0:
        assert lower == upper == omega == 0
    else:
        assert 0 < lower < upper < F(1, 2)
    print(f"d={d} t={t} pairs={d**4} omega={omega} flags={lower}, {upper}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for dim in (2, 3, 4):
        check(dim, F(dim+2, 2*(dim+1)))
        check(dim, F(4, 5))
    check(2, F(10127, 15000))
    print("Both moments, three anticommutators and reversed-product controls passed.")
