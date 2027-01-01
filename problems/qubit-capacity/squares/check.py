"""Exact, dependency-free checks for the relative-cost paper."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, prod


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def matrix(n, f):
    return tuple(tuple(Q(f(i, j)) for j in range(n)) for i in range(n))


def add(a, b, scale=1):
    return matrix(len(a), lambda i, j: a[i][j] + scale*b[i][j])


def pair(a, b):
    # Both arguments are real symmetric.
    return sum(x*y for row, col in zip(a, b) for x, y in zip(row, col))


def positive(a, rank=None):
    """Exact Schur elimination, checking the full row at a zero pivot."""
    n = len(a)
    if any(a[i][j] != a[j][i] for i in range(n) for j in range(i)):
        return False
    rows = [list(x) for x in a]
    count = 0
    for i in range(n):
        pivot = rows[i][i]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(rows[i][i:]):
                return False
            continue
        count += 1
        for j in range(i+1, n):
            for k in range(i+1, n):
                rows[j][k] -= rows[j][i]*rows[i][k]/pivot
    return rank is None or count == rank


def omega(a):
    return matrix(4, lambda i, j: -a[i][j] if i*j and i != j else a[i][j])


def pauli(weights, s, k=None, eps=None):
    # The common scale of the four boundary amplitudes cancels.
    w = (sum(weights), *weights)
    norm = sum(z*z for z in w)
    b = tuple(w[0]-x for x in weights)
    require(sum(x*x for x in b) == norm, "triangle normalization")
    v = tuple(Q(norm - 2*x*x, 2*b[i-1]*b[i-2]) for i, x in enumerate(b))
    p = prod(v)
    lam = (Q(1),) + tuple(s*2*b[i-1]*b[i-2]/norm for i in range(3))
    probs = tuple(s*Q(x*x, norm) + (1-s)/4 for x in w)
    require(min(probs) >= 0 and sum(probs) == 1, "invalid input Pauli law")
    require(lam == (Q(1),) + tuple(2*(probs[0]+x)-1 for x in probs[1:]),
            "radial multipliers")
    require(sum(x*y for x, y in zip(lam[1:], v)) == s, "cosine sum")
    require(sum(x*x for x in v) + 2*p == 1, "cosine square sum")
    H = matrix(4, lambda i, j: lam[i ^ j])
    D = matrix(4, lambda i, j: lam[i]*lam[j])
    require(positive(H) and positive(add(H, D, -1)), "Gram positivity")
    A = matrix(4, lambda i, j: v[i-1]*v[j-1] if i*j else 0)
    B = matrix(4, lambda i, j: A[i][j]*(2*v[5-i-j]**2-1)
               if i*j and i != j else A[i][j])
    T, U = add(A, B, -1), add(A, B)
    require(positive(A) and positive(B), "planar Gram")
    require(not any(map(any, add(T, omega(T)))), "transposed direction")
    gap = 2*(s-1)*(s+1-2*p)
    require(gap == pair(D, T)-pair(add(H, D, -1), U) > 0, "strict separation")
    require(pair(H, U) == 2+4*(s-1)*p, "first trace")
    require(pair(H, omega(U)) == 2-4*(s+1)*p, "second trace")
    if eps is None:
        eps = gap/6
    if k is None:
        k = 2+6*s*s*sum(x*x for x in v)/eps
    Delta = matrix(4, lambda i, j: -k if i == j == 0 else T[i][j])
    P = matrix(4, lambda i, j: k+2*s*s if i == j == 0 else
               -2*s*v[max(i, j)-1] if not i*j else U[i][j] + eps*(i == j))
    require(positive(add(P, Delta)) and positive(add(P, Delta, -1)),
            "two signs of the majorant")
    require(0 < pair(H, P) == k-gap+3*eps < k, "disk separation")
    if min(v) >= 0:
        require(positive(omega(P)) and pair(H, omega(P)) <= pair(H, P),
                "stronger test for nonobtuse rays")
    else:
        require(pair(H, omega(P)) > pair(H, P), "obtuse control")
    return probs, lam, v, gap, pair(H, P), H, D, Delta, P


def polynomial_tests():
    # With x near 0 and -2, 1+x/2 is already a separator on disks
    # of radius 1/8. Check the majority composition and its coefficients.
    for h in (1, 3, 5, 9, 17):
        z = [Q(0)]*(h+1)
        for j in range(h//2+1, h+1):
            for i in range(j+1):
                z[i+h-j] += Q(comb(h, j)*comb(j, i)*(-1)**(h-j), 2**(i+h-j))
        reflected = [sum(z[i]*comb(i, j)*(-2)**(i-j)*(-1)**j
                         for i in range(j, h+1)) for j in range(h+1)]
        require(z[0] == 1 and reflected[0] == 0 and
                all(z[i] == -reflected[i] for i in range(1, h+1)), "reflection")
        cost = 2*sum(abs(z[j])*Q(1, 16)**j for j in range(1, h+1))
        require(cost**2 <= 16*Q(17, 64)**h, "Cauchy estimate")
    for n in range(1, 80):
        for j in range(n+1):
            require(comb(n, j)*j**j*(n-j)**(n-j)*(n+1) >= n**n, "binomial mode")


def lifted_tests(sample):
    # Test reflection before taking any trace. For each matrix entry
    # multiply the n linear factors m_ij + y*Delta_ij. Its coefficient
    # of y^j, divided by (n choose j), is the symmetrized tensor entry.
    _, _, _, _, _, H, D, Delta, P = sample
    k = -Delta[0][0]
    n = 3
    a = [Q(3, 5), Q(-2, 9), Q(1, 17), Q(-1, 71)]
    b = [sum(a[i]*comb(i, j)*(-2*k)**(i-j)*(-1)**j
             for i in range(j, n+1)) for j in range(n+1)]
    contractions = [Q(0), Q(0), Q(0), Q(0)]
    for pairs in product(tuple(product(range(4), repeat=2)), repeat=n):
        coeff, sign = [Q(1)], 1
        for i, j in pairs:
            m = int(i == j == 0)
            if i*j and i != j:
                sign *= -1
            coeff = [m*x + Delta[i][j]*y for x, y in
                     zip(coeff+[Q(0)], [Q(0)]+coeff)]
        def evaluate(weights):
            return sum(q*x/comb(n, j) for j, (q, x) in enumerate(zip(weights, coeff)))
        x = evaluate(a)
        require(sign*x == evaluate(b), "entrywise tensor reflection")
        for i, M in enumerate((H, D, omega(H), omega(D))):
            contractions[i] += x*prod(M[g][h] for g, h in pairs)
    for value, weights, M in zip(contractions, (a, a, b, b), (H, D, H, D)):
        require(value == sum(q*pair(M, Delta)**j for j, q in enumerate(weights)),
                "tensor trace identity")


def angles(terms):
    """Derive the 15-dimensional swap polynomial separately from elimination."""
    def dot(u, v):
        return sum(a*b for a, b in zip(u, v))
    def multiply(u, v):
        p = [Q(0)]*(len(u)+len(v)-1)
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                p[i+j] += x*y
        return p

    labels = list(product(terms, range(3)))
    # Matrix in the non-normalized basis p_h (x) e_i.
    m = [[Q(dot(u, v)*s[i]*r[j], dot(u, u)*dot(r, r))
          for (v, s), j in labels] for (u, r), i in labels]
    n = len(m)
    a = matrix(n, lambda i, j: i == j)
    char = [Q(1)]
    for k in range(1, n+1):
        b = [[dot(row, col) for col in zip(*a)] for row in m]
        char.append(-sum(b[i][i] for i in range(n))/k)
        for i in range(n):
            b[i][i] += char[-1]
        a = b
    poly = [Q(1, 1728)]
    for _ in range(6):
        poly = multiply(poly, [1, -1])
    for f in ((24, 12, -12, -3, 1), (72, 36, -48, -15, 4, 1)):
        poly = multiply(poly, f)
        for sign in (1, -1):
            shifted = [sum(c*sign**i*comb(i, j)*Q(15, 16)**(i-j)
                           for i,c in enumerate(reversed(f)) if i >= j)
                       for j in range(len(f))]
            require(all(x*shifted[0] > 0 for x in shifted), "root bound")
    require(poly == char, "swap characteristic polynomial")


def tiles():
    # Build the projection onto the five real orthogonal product vectors.
    terms = [((1, 0, 0), (1, -1, 0)), ((1, -1, 0), (0, 0, 1)),
             ((0, 0, 1), (0, 1, -1)), ((0, 1, -1), (1, 0, 0)),
             ((1, 1, 1), (1, 1, 1))]
    angles(terms)
    vectors = [[x*y for x in a for y in b] for a, b in terms]
    q = matrix(9, lambda i, j:
               sum(Q(v[i]*v[j], sum(z*z for z in v)) for v in vectors))
    def square(m):
        return matrix(len(m), lambda i, j: sum(x*y for x, y in zip(m[i], m[j])))
    require(positive(q, rank=5) and square(q) == q, "Tiles projector")
    require(all(q[i][j] == q[8-i][8-j] == q[i//3*3+j%3][j//3*3+i%3]
                for i in range(9) for j in range(9)), "Tiles symmetries")
    def swap(i):
        return i//9*9 + (i%3)*3 + (i//3)%3
    q1 = matrix(27, lambda i, j: q[i//3][j//3]*(i%3 == j%3))
    q2 = matrix(27, lambda i, j: q1[swap(i)][swap(j)])
    t = add(q1, q2)
    require(positive(t, rank=24), "intersection dimension")
    require(positive(add(square(t), t, -Q(1, 16))), "intersection gap")

    def column(x, y, z):
        a, b = (x, x, y), (y, y, -z-Q(5, 2)*y)
        c, d = (y, z, z), (-x-Q(5, 2)*y, y, y)
        mid = tuple(-2*sum(r) for r in zip(a, b, c, d))
        return a+a+b+d+mid+b+d+c+c
    cols = [column(1, 0, 0), column(0, 1, 0), column(0, 0, 1)]
    for n, v in enumerate(cols):
        require(v[::-1] == cols[2-n], "reversal of the support basis")
        require(all(v[i] == v[swap(i)] for i in range(27)), "swap symmetry")
        require(all(sum(a*b for a, b in zip(row, v)) == 0 for row in t),
                "basis belongs to the kernel")
    require(positive(matrix(3, lambda i, j: sum(x*y for x,y in zip(cols[i], cols[j]))),
                     rank=3), "independent columns")
    def functional(m):
        return 4*m[0][0]+2*m[0][2]+20*m[0][3]+19*m[2][3]
    for u, v, w, h in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]:
        coeff = ((u, w, h), (w, v, w), (h, w, u))
        m = matrix(9, lambda i, j: sum(
            weight*cols[a][3*i+k]*coeff[a][b]*cols[b][3*j+k]
            for k, weight in enumerate((1, 4, 1)) for a,b in product(range(3), repeat=2)))
        require(functional(m) == 0, "four-entry identity")
    eta = Q(1, 10**6)
    target = matrix(9, lambda i, j: (1+eta)*(i == j)-q[i][j])
    require(functional(target) == -3+4*eta, "four target entries")
    require(Q(9,4)*5*(1+eta) < 12, "support discarded by one projector")
    require(4**2 + Q(2**2+20**2+19**2, 2) < 400, "dual norm")
    require(400*18*768*eta < Q(2352,1000)**2 < functional(target)**2, "contradiction margin")
    # The exact signed coefficient vanishes on the kernel even without a
    # positivity constraint on its three-by-three coefficient matrix.
    print("Tiles: rank 24, gap at least 1/16, marginal obstruction at eta = 10^-6.")


def main():
    s = Q(10127, 10000)
    target = pauli((1, 1, 1), s, k=Q(200), eps=Q(1, 100))
    require(target[0] == (Q(15127, 20000),) + (Q(4873, 60000),)*3,
            "depolarizing probabilities")
    require(target[1][1:] == (Q(10127, 15000),)*3, "target multiplier")
    require(target[3:5] == (Q("0.04477258"), Q("199.98522742")), "target numbers")
    print("Target: gap = 0.04477258, r = 199.98522742, k = 200 (exact)")
    for w, v in [((1, 1, 2), (Q(1, 3), Q(1, 3), Q(7, 9))),
                 ((1, 4, 4), (Q(-7, 25), Q(4, 5), Q(4, 5)))]:
        data = pauli(w, Q(1001, 1000))
        require(data[2] == v and min(data[0]) > 0, "example data")
    counts = dict(acute=0, right=0, obtuse=0)
    for weights in combinations_with_replacement(range(1, 8), 3):
        w = (sum(weights), *weights)
        norm = sum(x*x for x in w)
        for s in (Q(1001, 1000), Q(norm, norm - 4*min(w)**2)):
            data = pauli(weights, s)
            lo = min(data[2])
            counts["acute" if lo > 0 else "right" if lo == 0 else "obtuse"] += 1
    print("Radial laws, including singular endpoints:", counts)
    tiles()
    polynomial_tests()
    lifted_tests(target)
    print("Passed polynomial, binomial, and entrywise tensor checks.")


if __name__ == "__main__":
    main()
