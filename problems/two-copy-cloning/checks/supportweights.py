"""Exact tests for the weight transition in paper/supportweights.tex.

Use Python 3.10 or newer. No optimizer, packages or input files are needed.
The paper proves the all-parameter assertions separately.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Enable assertions.")

LABELS = range(4)
BITS = range(2)


def tr(a):
    return tuple(zip(*a, strict=True))


def ip(a, b):
    return sum(x*y for u, v in zip(a, b, strict=True)
               for x, y in zip(u, v, strict=True))


def scaled(k, a):
    return tuple(tuple(k*x for x in row) for row in a)


def add(*terms):
    return tuple(tuple(map(sum, zip(*rows, strict=True)))
                 for rows in zip(*terms, strict=True))


def sub(a, b):
    return add(a, scaled(-1, b))


def mm(a, *args):
    for b in args:
        cols = tr(b)
        a = tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                        for col in cols) for row in a)
    return a


def norm(a):
    return ip(a, a)


def pos(a):
    """Exact positive semidefinite test, allowing zero pivots."""
    assert tr(a) == a
    while a:
        d, *v = a[0]
        assert d >= 0
        if d:
            a = tuple(tuple(d*x-y*z for x, z in zip(row[1:], v, strict=True))
                      for row, y in zip(a[1:], v, strict=True))
        else:
            assert not any(v)
            a = tuple(row[1:] for row in a[1:])


def plane(s, d, sigma, eps, R, B):
    # Scale the two matrices by sqrt(3). In the oblique basis e,f
    # their outer-product coefficients are rational.
    gram = ((F(1), F(1, 2)), (F(1, 2), F(1)))
    swap = ((0, 1), (1, 0))
    u = ((1, -1), (0, 2))
    X = mm(u, ((3*R, 1), (1, B)), tr(u))
    Y = mm(swap, X, swap)
    A = mm(((1, 0),), gram, X)
    B = mm(((0, 1),), gram, Y)
    total = ip(X, mm(gram, X, gram))+ip(Y, mm(gram, Y, gram))
    r = ip(X, mm(gram, Y, gram))
    h, k = add(A, B), sub(A, B)
    cost = s*total-4*r-d*ip(h, mm(h, gram))
    assert cost == sigma*ip(k, mm(k, gram))+6*eps


def coefficients(s, sigma=F(0)):
    """Check the coefficients, matrices and plane witness at one input."""
    s = F(s)
    assert s > 2
    if s*s-s <= 10:
        assert sigma == 0
        eps = F(0)
        den = 7*s+10
        d = 4*(s*s-4)/den
        R, B = 2*(s+1)/(s+4), 2/(s+4)
        h = (s-2)*(10+s-s*s)*(s+4)/(2*den*(s+1)**2)
        ell = 2*(s-2)**3*(3*s+8)/(den*(s+4)**2)
        rho = 2+3*d-s+h
        x = s-d-rho
        c = 2+d-(rho+h/2)*R
        j = 2+(s-2)*B/2
        m = (2*s-d-rho*R*R-2*ell)/2
        v = 2+d-ell/2-rho*R*R
        assert x*s-4 == h*(3*s*s+4*s+4)/(s+4)
        assert 3*R*x == 2*c+6*B
        assert 3*R*c == m+v+3*B*j
        assert 6*R == 2*j+3*B*s
        y, a, b = s-2, (s+1)**2, (s+4)**2
        p, q, r, u = 2*x-h, 2*c+h*R, 2*m-h*R*R, 4-3*ell+h*R*R
        assert 2*m-u == (s-2)*B*B
        assert 2*den*a*p == 1728+936*y+102*y**2-29*y**3-5*y**4
        assert den**2*a*b*(p*r-q**2) == (
            165888*y+509184*y**2+373344*y**3+102860*y**4
            + 1898*y**5-4732*y**6-919*y**7-55*y**8)
        assert den*b*(u*(s+2)-16)/2 == (
            1920*y+1088*y**2+2*y**3-77*y**4-10*y**5)
        assert den*b*(m-v) == 480*y+404*y**2+97*y**3+7*y**4
        assert den**2*b*(2*d*d-(4+d)*ell)/8 == (
            y*y*(2304+1584*y+366*y**2+33*y**3+y**4))
    else:
        d = (s-2)*(s+1)/(2*s)
        assert 0 <= sigma <= d
        t = 2/s
        theta = 1-t
        z = 1+(d-sigma)/theta
        k = (z+3)/((4-t)*z+3*t)
        u = 1-t*k
        eps = theta*(s-3-(2-t)*k)
        h = F(0)
        rho = theta*z
        R, B = 1+u/z, t*k
        ell = theta*u*u*(1-1/z)/2
        x, j = 2*t, 2+theta*k
        c = t*j
        m = 2-3*ell/2+t*theta*k*k
        v = 2+d-sigma-ell/2-rho*R*R
        assert m+v == t*j*j
        assert (1-3/z)*u == 2-4*k
        assert 2*m-t*j*j == theta*((1+u)**2+t*k*k)-3*ell
        if sigma == 0:
            assert eps == 2*(s-2)*(s*s-s-10)/((2*s+3)*(s+1))
        if sigma == d:
            assert eps == (s-2)*(s*s-4*s-1)/(s*(s+1))
    assert min(h, rho, ell) >= 0 and ell/2 <= d*d/(d+4)
    assert x+rho == s-d-sigma
    assert 2*m+rho*R*R+2*ell+eps == 2*s-d-sigma
    M = (((x, c), (c, m)), ((m, j), (j, s)))
    C = {
        (0, 0): ((x-h, c+h*R), (c+h*R, m-h*R*R)),
        (0, 1): ((c, 2), (v, j)),
        (1, 0): ((c, v), (2, j)),
        (1, 1): ((4-3*ell-m+h*R*R, 4-j), (4-j, 2)),
    }
    for a0, b0 in product(BITS, repeat=2):
        pos(tuple(M[a0][i]+scaled(-1, C[a0, b0])[i] for i in BITS)
            + tuple(scaled(-1, C[b0, a0])[i]+M[b0][i] for i in BITS))
    # Average over transposition and check all sixteen positions.
    for a0, b0, i, l in product(BITS, repeat=4):
        target = F(4)
        for a1, b1, i1, l1 in ((a0, b0, i, l), (i, l, a0, b0)):
            if a1 == l1 == 0:
                target += 2*(d-sigma-rho*R**(i1+b1))
                if i1 == b1 == 1:
                    target -= ell
            if a1 == b1 == 0 and i1 == l1 == 1:
                target -= 3*ell
        assert C[a0, b0][i][l]+C[i, l][a0][b0] == target
    plane(s, d, sigma, eps, R, B)


def chi(i, j):
    return 1 if not i or not j or i == j else -1


def axes(j, walsh):
    return tuple(tuple((F(chi(i, j), 2) if walsh else F(i == j))*(r == k)
                       for k in BITS) for i, r in product(LABELS, BITS))


def unit(a, b):
    return ((F(a),), (F(b),))


def samples(walsh):
    # Two-dimensional private space. A support can fail to commute with
    # other address projections. The second list is incomplete.
    I = [axes(i, walsh) for i in LABELS]
    raw = [unit(1, 0), unit(0, 1), unit(F(3, 5), F(4, 5)),
           unit(F(5, 13), -F(12, 13))]
    rot = ((0, -1), (1, 0))
    private = [raw[(i+walsh) % 4] for i in LABELS]
    u = [mm(I[i], private[i]) for i in LABELS]
    w = [mm(I[i], rot, private[i]) for i in LABELS]
    for i in (0, 1):
        a, b = w[i], w[i+2]
        w[i] = add(scaled(F(3, 5), a), scaled(F(4, 5), b))
        w[i+2] = sub(scaled(F(4, 5), a), scaled(F(3, 5), b))
    data = []
    for i in LABELS:
        v = w[(i+1) % 4]
        if walsh and i == 3:
            v = scaled(0, v)
        H, W = mm(u[i], tr(u[i])), mm(v, tr(v))
        P = add(H, W)
        E = mm(I[i], tr(I[i]))
        X = add(scaled(i-1+walsh, H), scaled(2-i, W),
                scaled(1+i+walsh, add(mm(u[i], tr(v)), mm(v, tr(u[i])))))
        assert mm(P, P) == P and mm(P, E) == mm(E, P) == H
        assert mm(P, X, P) == X == tr(X)
        assert all(not norm(mm(P, a)) for a, *_ in data)
        data.append((P, X, I[i], H, W))
    return data


def sharp(a):
    return tuple(tuple(a[k][2*i+r] for i, k in product(LABELS, BITS))
                 for r in BITS)


def array_test():
    X, Y = samples(False), samples(True)
    D = 0
    rows = []
    cells = []
    for group in (X, Y):
        L = [{(a, b): mm((H, W)[a], x, (H, W)[b])
              for a, b in product(BITS, repeat=2)} for _, x, _, H, W in group]
        cells.append(L)
        rows.append([add(*(mm(tr(I), L[i][0, k])
                           for i, (_, _, I, _, _) in enumerate(group))) for k in BITS])
        D += sum(norm(l[0, 1]) for l in L)
    (A0, A1), (B0, B1) = rows
    assert D == norm(A1)+norm(B1)
    assert A0 == sharp(A0) and B0 == sharp(B0)
    assert ip(A1, B1) != ip(A1, sharp(B1))
    K = {}
    for a, b, i, j in product(BITS, repeat=4):
        K[a, b, i, j] = sum(chi(p, q)*ip(cells[0][p][a, i], cells[1][q][j, b])
                            for p, q in product(LABELS, repeat=2))
    assert all(v == K[i, j, a, b] for (a, b, i, j), v in K.items())
    for a, b in product(BITS, repeat=2):
        assert 2*K[0, b, a, 0] == ip(rows[0][a], rows[1][b])
    assert sum(K.values()) == sum(chi(i, j)*ip(X[i][1], Y[j][1])
                                  for i, j in product(LABELS, repeat=2))
    U, V = {}, {}
    indices = list(product(LABELS, repeat=2))
    for i, j in indices:
        U[i, j] = scaled(chi(i, j), mm(tr(X[i][2]), cells[0][i][0, 1], Y[j][2]))
        V[i, j] = mm(tr(X[i][2]), cells[1][j][1, 0], Y[j][2])
    assert sum(ip(U[k], V[k]) for k in indices) == K[0, 0, 1, 1]
    L = {k: sub(V[k], U[k]) for k in indices}

    def proj(a):
        return {(i, j): scaled(F(1, 4), add(*(a[i, l] for l in LABELS)))
                for i, j in indices}

    def dual(a):
        return {(i, j): scaled(F(chi(i, j), 4),
                               add(*(scaled(chi(l, j), a[l, j]) for l in LABELS)))
                for i, j in indices}

    P, Q = proj(L), dual(L)
    assert all(not norm(a) for a in [*proj(U).values(), *dual(V).values()])
    assert sum(ip(P[k], Q[k]) for k in indices) == -ip(A1, sharp(B1))/8
    assert sum(norm(P[k])+norm(Q[k]) for k in indices) == D/4
    PQ, QP = proj(Q), dual(P)
    W = {k: scaled(F(4, 3), sub(add(P[k], Q[k]), add(PQ[k], QP[k])))
         for k in indices}
    assert proj(W) == P and dual(W) == Q
    rem = sum(norm(sub(L[k], W[k])) for k in indices)
    assert rem > 0 and 3*rem == 2*D-ip(A1, sharp(B1))-6*K[0, 0, 1, 1]
    print("Private transpose and incomplete supports verified, remainder", rem)


def main():
    low = [2+F(i, 20) for i in range(1, 35)]+[F(3701562, 10**6)]
    high = [F(3701563, 10**6), F(4), F(51970425, 10**7), F(11), F(10**5)]
    for s in low:
        coefficients(s)
    for s in high:
        t = 2/s
        d = (s-2)*(s+1)/(2*s)
        assert s*(4+2*t*t)-4*(1+2*t)-8*d == 0
        for i in range(11):
            coefficients(s, d*i/10)
    print("Positive matrices, coefficients and attainment verified at",
          len(low)+11*len(high), "rational inputs")
    array_test()


if __name__ == "__main__":
    main()
