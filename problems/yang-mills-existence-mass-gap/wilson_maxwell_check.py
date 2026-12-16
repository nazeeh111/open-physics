"""Finite checks for 'A gapless stress tensor limit of isotropic Wilson plaquettes'.

Run with python3 wilson_maxwell_check.py. No external packages are needed.
The integer determinants, modular ranks and rational contractions below test
the identities used in the proof. The floating point checks of the Fourier
and thermal formulas are diagnostic. None of these computations certifies
the limiting integrals or establishes a gap for calibrated Yang--Mills.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import asinh, cos, cosh, fsum, isclose, log, pi, sin, sinh, sqrt, tanh
import sys


def det(rows):
    """Integer determinant by fraction-free elimination with pivoting."""
    a = [list(row) for row in rows]
    n = len(a)
    sign = previous = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            j = next((j for j in range(k + 1, n) if a[j][k]), None)
            if j is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            left = a[i][k]
            for j in range(k + 1, n):
                numerator = pivot * a[i][j] - left * a[k][j]
                a[i][j], rem = divmod(numerator, previous)
                assert rem == 0
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def rank_mod_prime(rows, prime=1009):
    """Row rank over a prime field. Integer rank over R is at least this."""
    basis = {}
    for source in rows:
        row = dict(source)
        while row:
            pivot = min(row)
            coeff = row[pivot]
            if pivot not in basis:
                scale = pow(coeff, -1, prime)
                basis[pivot] = {j: (x * scale) % prime for j, x in row.items()}
                break
            for j, x in basis[pivot].items():
                a = (row.get(j, 0) - coeff * x) % prime
                if a:
                    row[j] = a
                else:
                    row.pop(j, None)
    return len(basis)


def grid(L, M, shift):
    sites = list(product(range(M), range(L), range(L), range(L)))
    number = {x: i for i, x in enumerate(sites)}

    def adjacent(x, j):
        y = list(x)
        y[j] += 1
        if j == 0 and y[0] == M:
            # (M,w) is a period. Advancing across time subtracts w.
            y = [0] + [(y[k + 1] - shift[k]) % L for k in range(3)]
        if j:
            y[j] %= L
        return number[tuple(y)]

    return sites, [[adjacent(x, j) for j in range(4)] for x in sites]


def curvature_rows(sites, nbr, M, charged):
    """Linearized plaquette with one adjoint rotation at the temporal seam."""
    def phase(i, j):
        return -1 if charged and j == 0 and sites[i][0] == M - 1 else 1

    for i, nn in enumerate(nbr):
        for u, v in combinations(range(4), 2):
            yield {4*i+u: 1, 4*nn[u]+v: phase(i, u),
                   4*nn[v]+u: -phase(i, v), 4*i+v: -1}


def lattice_identities(L, M, shift):
    sites, nbr = grid(L, M, shift)
    V = len(sites)
    neutral = rank_mod_prime(curvature_rows(sites, nbr, M, False))
    charged = rank_mod_prime(curvature_rows(sites, nbr, M, True))
    assert 3 * neutral == 9 * V - 9
    assert neutral + 2 * charged == 9 * V - 3

    # The based gauge Gram matrix is the rooted Laplacian.
    laplace = [[0] * V for _ in range(V)]
    for i, nn in enumerate(nbr):
        for j in nn:
            laplace[i][i] += 1
            laplace[j][j] += 1
            laplace[i][j] -= 1
            laplace[j][i] -= 1
    determinant = V * det([row[1:] for row in laplace[1:]])
    assert determinant > 0

    # Compute the same log determinant in two independent frequency bases.
    direct = []
    compressed = [2 * log(M)]
    for k in product(range(L), repeat=3):
        spatial = sum(4 * sin(pi * a / L)**2 for a in k)
        angle = 2 * pi * sum(a*b for a, b in zip(k, shift)) / L
        for j in range(M):
            if j or any(k):
                direct.append(log(spatial + 4 * sin((2*pi*j - angle)/(2*M))**2))
        if any(k):
            omega = 2 * asinh(sqrt(spatial)/2)
            compressed.append(log(2*(cosh(M*omega) - cos(angle))))
    for result in (fsum(direct), fsum(compressed)):
        assert isclose(result, log(determinant), rel_tol=1e-13, abs_tol=1e-12)
    print(f"  {L}^3 x {M}, w={shift}, ranks {3*neutral} and "
          f"{neutral+2*charged}, det' has {len(str(determinant))} digits")
    return determinant


def thermal_ratios(large=False):
    # The shorter run checks the same finite identities at fixed spatial
    # size 3 and neighboring temporal lengths 3, 4 and 5. Use --large
    # to center that comparison on the symmetric 4^4 torus.
    L = 4 if large else 3
    M = 4
    zero = (0, 0, 0)
    shift = (1, 1, 2) if large else (1, 2, 0)
    # Use 3^3 x 6 for a separate doubling check to keep all minors small.
    cases = sorted({(3, 3, zero), (3, 6, zero), (3, 4, (1, 2, 0)),
                    (L, 3, zero), (L, 4, zero), (L, 5, zero), (L, 4, shift)})
    print("Direct lattice checks")
    determinants = {case: lattice_identities(*case) for case in cases}

    def log_c(space, time, w=zero):
        volume = space**3 * time
        return (log(pi**3 / 4) + (9*volume - 3)/2 * log(2*pi)
                - (3*volume + 1) * log(2*pi**2) + 1.5 * log(volume)
                - 3 * log(determinants[space, time, w]))

    def modes(side):
        for k in product(range(side), repeat=3):
            if any(k):
                yield k, 2 * asinh(sqrt(sum(sin(pi*a/side)**2 for a in k)))

    curvature = log_c(L, 3) + log_c(L, 5) - 2*log_c(L, 4)
    curvature_pred = (-4.5 * log(1 - 1/M**2)
                      - 6 * fsum(log(1 - (sinh(o/2)/sinh(M*o/2))**2)
                                 for _, o in modes(L)))
    shear = log_c(L, 4, shift) - log_c(L, 4)
    shear_pred = -3 * fsum(
        log(1 + (sin(pi*sum(a*b for a, b in zip(k, shift))/L)
                 / sinh(M*o/2))**2) for k, o in modes(L))
    entropy = 2*log_c(3, 3) - log_c(3, 6)
    entropy_pred = -0.5*log(pi) - 6*fsum(log(tanh(3*o/2)) for _, o in modes(3))
    for name, value, predicted in (("curvature", curvature, curvature_pred),
                                    ("shift", shear, shear_pred),
                                    ("entropy finite part", entropy, entropy_pred)):
        assert abs(value - predicted) < 1e-10, (name, value, predicted)
        print(f"  {name} log ratio {value:.12f}, error {abs(value-predicted):.2g}")
    assert curvature > 0 > shear


def singular_coordinates():
    # Top singular pair n=e_0 in color and h=e_0 in the four directions.
    # Independently form the 12 columns of dC from variations of the
    # radial parameter, both directions and the orthogonal fiber.
    r = 4
    zero = lambda: [[0]*4 for _ in range(3)]
    count = 0
    for values in product((-1, 0, 1), repeat=6):
        u = [values[:3], values[3:]]
        c = [[r, 0, 0, 0], [0, *u[0]], [0, *u[1]]]
        a = sum(x*x for x in u[0])
        b = sum(x*x for x in u[1])
        d = sum(x*y for x, y in zip(*u))
        assert a+b < r*r
        minor_sum = sum((c[i][x]*c[j][y] - c[i][y]*c[j][x])**2
                        for i, j in combinations(range(3), 2)
                        for x, y in combinations(range(4), 2))
        assert minor_sum == r**2 * (a+b) + a*b - d*d
        vectors = [zero()]
        vectors[0][0][0] = 1
        for i in (1, 2):
            v = zero()
            v[0] = [-x for x in c[i]]
            v[i] = c[0][:]
            vectors.append(v)
        for j in (1, 2, 3):
            v = zero()
            for i in range(3):
                v[i][0] = -c[i][j]
                v[i][j] = c[i][0]
            vectors.append(v)
        for i, j in product((1, 2), (1, 2, 3)):
            v = zero()
            v[i][j] = 1
            vectors.append(v)
        jac = abs(det([sum(v, []) for v in vectors]))
        assert jac == r * ((r*r-a)*(r*r-b) - d*d)
        count += 1
    print(f"Singular chart Jacobian and commutator norm, {count} exact cases")


def maxwell_energy():
    basis = list(combinations(range(4), 2))
    count = 0
    for x in product(range(-2, 3), repeat=4):
        if not any(x):
            continue
        r2 = sum(t*t for t in x)
        # Remove the common multiplier 1/(pi^2 |X|^4).
        R = [[int(i == j) - Q(2*x[i]*x[j], r2) for j in range(4)]
             for i in range(4)]
        H = [[Q(i == j, 2) - Q(2*x[i]*x[j], r2) for j in range(4)]
             for i in range(4)]
        energy = Q(0)
        for (i, j), (k, l) in product(basis, repeat=2):
            cov = (H[i][k]*(j == l) - H[i][l]*(j == k)
                   - H[j][k]*(i == l) + H[j][l]*(i == k))
            assert cov == R[i][k]*R[j][l] - R[i][l]*R[j][k]
            energy += Q(3, 2) * cov**2 * (1 if (i == 0) == (k == 0) else -1)
        v = Q(r2 - x[0]*x[0], r2)
        # For f(u), u=|x_sp|^2, Delta_sp f = 6 f' + 4u f''.
        laplacian_twice = 60*6 - 80*24*v + 16*120*v**2
        assert 40*energy == laplacian_twice == 40*(9-48*v+48*v**2)
        count += 1
    print(f"Maxwell curl, stress contraction and biharmonic kernel, {count} exact cases")


def interval_witness():
    def d(t):
        return (Q(t)+1)**-8 - 2*(Q(t)+2)**-8 + (Q(t)+3)**-8

    def k(t):
        return d(t+1) - d(t)/4

    assert d(5)/d(4) < Q(1, 5)
    times = [Q(3, 2), Q(2)]
    weights = [Q(-1, 5), Q(4, 5)]
    form = sum(a*b*k(t+u) for t, a in zip(times, weights)
               for u, b in zip(times, weights))
    assert k(3) < 0 and k(4) < 0
    assert form == (k(3)-8*k(Q(7, 2))+16*k(4))/25 > Q(1, 10**9)
    print(f"Single-time upper ratio {float(d(5)/d(4)):.12f}")
    print(f"Two-time normalized signed form in units of 9/pi^4: {form}")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--large"]):
        raise SystemExit("Usage: python3 wilson_maxwell_check.py [--large]")
    singular_coordinates()
    maxwell_energy()
    interval_witness()
    thermal_ratios(large="--large" in sys.argv)
