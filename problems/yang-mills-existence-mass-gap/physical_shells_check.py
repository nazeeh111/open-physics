"""Finite stress tests for Wilson observations at fixed physical separation.

Uses only exact rational arithmetic and small integer combinatorics. The
tests probe estimates and counterexamples. They do not sample a Wilson
limit, prove a posterior estimate or measure a physical mass.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product


def path_check(W):
    # Construct the individual oriented unit steps, forgetting orientation
    # only after reducing to the positive edge. Each order is tested.
    sites = list(product(range(W), repeat=4))
    for order in permutations(range(4)):
        counts = Counter()
        for x, y in product(sites, repeat=2):
            z = list(x)
            for i in order:
                for j in range(min(z[i], y[i]), max(z[i], y[i])):
                    z[i] = j
                    counts[(i, tuple(z))] += 1
                z[i] = y[i]
            assert tuple(z) == y
        for (i, z), c in counts.items():
            assert c == 2*(z[i]+1)*(W-z[i]-1)*W**3
            assert c <= W**5


def weight_check():
    # The four-dimensional coefficients are products of these arrays.
    trials = 0
    for L in (3, 5, 7, 11):
        center = L//2
        u = Counter({0: 1})
        for J in range(1, 11):
            v = Counter()
            for x, k in u.items():
                for j in range(-center, center+1):
                    v[x+j] += k
            u = v
            assert sum(u.values()) == L**J
            assert all(u[x] == u[-x] for x in u)
            assert max(u.values())**4 <= L**(4*J-4)
            assert 2*max(u) <= J*L
            # For a fixed positive link, sum weights of all paths
            # through that link at the maximal transverse slice.
            for edge in range(min(u), max(u)+L):
                num = max(u.values())**3 * sum(u[edge-j] for j in range(L))
                assert num*L**3 <= L**(4*J)
                trials += 1
    return trials


def seam_check():
    # Doubled coordinates, including off-grid centers. In each coordinate
    # both signs of the old center can occur after repeated reflections.
    trials = 0
    for side in (31, 37, 53):
        for h in (1, 2, 3):
            for center in range(2*side):
                for base in range(0, 4*side, 2):
                    if abs(base-center) < 2*(6*h+8):
                        continue
                    ok = False
                    for cut in range(0, 2*side, 2):
                        def index(x):
                            return (x-cut)//(2*side)

                        def safe(x):
                            return min((x-cut) % (2*side), (cut-x) % (2*side)) >= 2*h

                        if (safe(base) and safe(center) and safe(-center)
                                and index(base) != index(center)):
                            ok = True
                            break
                    assert ok, (side, h, center, base)
                    trials += 1
    return trials


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def mat(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def add(a, b, sign=1):
    return [[x+sign*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def trans(a):
    return [list(col) for col in zip(*a)]


def inverse(a):
    n = len(a)
    b = [r[:] + u for r, u in zip(a, eye(n))]
    for j in range(n):
        k = next(i for i in range(j, n) if b[i][j])
        b[j], b[k] = b[k], b[j]
        q = b[j][j]
        b[j] = [Q(x, q) for x in b[j]]
        for i in range(n):
            if i != j:
                c = b[i][j]
                b[i] = [x-c*y for x, y in zip(b[i], b[j])]
    return [row[n:] for row in b]


def norm(a):
    return max(sum(abs(x) for x in row) for row in a)


def reset_check():
    # The identity chain preserves a rare event at every time. Independent
    # resets make the exponent exactly the number of components hit.
    p = Q(1, 10**9)
    mu = [[1-p, p]]
    K = eye(2)
    J = mu*2
    T = [[0, 0], [0, 1]]
    one = [[1], [1]]
    trials = 0
    n = 6
    for resets in product(range(2), repeat=n-1):
        for selected in product(range(2), repeat=n):
            f = one
            blocks = 0
            paid = False
            for i, bit in enumerate(selected):
                if bit:
                    f = mat(T, f)
                    if not paid:
                        paid = True
                        blocks += 1
                if i+1 < n:
                    if resets[i]:
                        paid = False
                    f = mat(J if resets[i] else K, f)
            assert mat(mu, f)[0][0] == p**blocks
            trials += 1
    R = add(K, J, -1)
    assert mat(R, R) == R
    absolute = [[abs(x) for x in row] for row in R]
    assert mat(mu, mat(absolute, one))[0][0] < 4*p
    power = R
    for _ in range(n-1):
        power = mat(R, power)
    # A mass bound at every step alone cannot imply its product.
    assert power == R and p > (4*p)**n
    return trials


def forward_test():
    # Realize a sequence of bounded kernels with two leading coordinates on
    # a normalized Walsh basis. Both input and output leading planes move.
    H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
    W = trans(H[1:])
    assert mat(trans(W), W) == scale(4, eye(3))
    Pi = [[Q(1, 4)]*4 for _ in range(4)]
    H0 = [[Q(0)]*3 for _ in range(3)]
    P = [[1, 0], [0, 1], [0, 0]]
    trials = 0
    for signs in product((-1, 1), repeat=5):
        A = eye(3)
        residual = eye(3)
        errors = []
        leading = []
        bounds = Q(1)
        previous = None
        for j, s in enumerate(signs):
            q = 97+4*j
            v = [[Q(1), Q(0), Q(s, 10)], [Q(0), Q(1), Q(-1, 8)]]
            u = [[Q(0), Q(s)], [Q(-s), Q(0)], [Q(1, 11), Q(s, 13)]]
            d = scale(Q(1, q), [[1, s, -1], [s, 0, 1], [1, -1, s]])
            step = add(mat(u, v), d)
            actual = add(Pi, scale(Q(1, 4*q**4), mat(W, mat(step, trans(W)))))
            assert all(min(row) > 0 and sum(row) == 1 for row in actual)
            assert all(sum(col) == 1 for col in zip(*actual))
            if previous is not None:
                assert norm(inverse(mat(v, previous))) < 2
            previous = u
            z = mat(v, A)
            A = mat(step, A)
            residual = mat(d, residual)
            leading = [mat(d, L) for L in leading] + [mat(u, z)]
            expansion = residual
            for t in leading:
                expansion = add(expansion, t)
            assert A == expansion
            errors.append(norm(add(A, leading[-1], -1)))
            bounds *= Q(12, q)
        assert errors[-1] < Q(1, 10)
        right = mat(P, inverse(mat(z, P)))
        fast = add(eye(3), mat(right, z), -1)
        assert norm(mat(z, fast)) == 0
        assert norm(mat(A, fast)) <= bounds
        # A two-sided covariance in the symmetric model with true middle.
        C = mat(trans(A), A)
        cross = mat(C, P)
        pivot = mat(trans(P), cross)
        J = mat(cross, mat(inverse(pivot), trans(cross)))
        R = add(C, J, -1)
        assert R == mat(trans(fast), mat(R, fast))
        assert norm(R) <= bounds**2 and R != H0
        trials += 1

    # Singular center: one rank-one channel on each arm, but the
    # center interchanges the leading and suppressed directions.
    eps = Q(1, 100)
    tail = [[1, 0], [0, eps]]
    swap = [[0, 1], [1, 0]]
    full = mat(tail, mat(swap, tail))
    assert mat(full, full) == scale(eps**2, eye(2))
    assert full == scale(eps, swap)
    return trials


def transport_test():
    # Directly test the variable-coefficient cone and the zero-final
    # recurrence for worst signed errors, using exact rational arithmetic.
    h = [3, 5, 7, 4, 3, 6, 7, 5]
    a = [Q(1, 16*x**7) for x in h]
    trials = 0
    for signs in product((-1, 1), repeat=len(h)-1):
        B = eye(2)
        prefixes = [B]
        for j, s in enumerate(signs):
            b = [[a[j], h[j]], [s*h[j+1]*a[j], Q(1, h[j])]]
            B = mat(b, B)
            prefixes.append(B)
        # For nonnegative state variables the inequalities use |z|.
        # The signed transfer x' = alpha*x + h*z may reduce x, so we use
        # a separate dominating x starting at one in the backward test.
        x = Q(1)
        u = [[Q(1)], [Q(-B[1][0], B[1][1])]]
        for j, A in enumerate(prefixes):
            y, z = [abs(row[0]) for row in mat(A, u)]
            assert y <= x and z <= 2*h[j]*h[min(j+1, len(h)-1)]*a[j]*x
            x = a[j]*x+h[j]*z
        assert z == 0
        x, z = Q(1), Q(1, h[0])
        for j, s in enumerate(signs):
            x1 = a[j]*x+h[j]*z
            z1 = z/h[j] + s*h[j+1]*a[j]*x
            assert z1 >= z/(2*h[j]) and x1 <= 4*h[j+1]**4*z1
            x, z = x1, z1
        trials += 1
    return trials


for width in (2, 3):
    path_check(width)
print("Checked all coordinate orders on two four-dimensional patches")
print("Offset path sums", weight_check(), "seam tests", seam_check())
print("Reset partitions", reset_check(), "kernel systems", forward_test())
print("Variable transport sequences", transport_test())
print("Persistent-event and singular-center counterexamples verified")
print("Finite controls only. No physical threshold or continuum limit computed.")
