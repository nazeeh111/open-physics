"""Deterministic finite checks of transition-threshold.tex.

Uses only the Python standard library. These are algebraic controls and
numerical linear-algebra diagnostics, not estimates of a Yang--Mills gap.
"""

from cmath import exp
from fractions import Fraction as Q
from itertools import combinations, product
from math import atan2, cos, pi, sin, sqrt


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def nonnegative(matrix):
    """Exact rational Schur complements, including singular pivots."""
    a = [row[:] for row in matrix]
    for k in range(len(a)):
        check(a[k][k] >= 0, "negative principal pivot")
        if a[k][k] == 0:
            check(all(t == 0 for t in a[k][k:]), "singular row is not zero")
            continue
        for i, j in product(range(k + 1, len(a)), repeat=2):
            a[i][j] -= a[i][k] * a[k][j] / a[k][k]


def thermal_clipping():
    # Finite spectral weights, exact time powers, arbitrary matrix entries.
    lam = [Q(1), Q(2, 3), Q(1, 4), Q(0)]
    size = 5
    count, strict = 0, 0
    for n, w, t in product((17, 20, 31), (1, 3, 4), (0, 1, 2, 5, 8)):
        r = n - 2 * w - t
        if r <= 0:
            continue
        matrices = [[[Q(0) for _ in range(size)] for _ in range(size)]
                    for _ in range(3)]
        for a, b in product(range(len(lam)), repeat=2):
            x, y = lam[a], lam[b]
            # Python's 0**0=1 implements the identity on the null space.
            full = x**r * y**t
            clipped = (x**(r+t) * min(1, y/x)**t if x else 0)
            back = y**(r+t)
            strict += full > clipped
            v = [Q((3*a+2*b+i*i+4*a*b*i) % 11 - 5, i+1)
                 for i in range(size)]
            weights = (clipped, full-clipped, Q(t, r)*back-full+clipped)
            for matrix, scalar in zip(matrices, weights):
                for i, j in product(range(size), repeat=2):
                    matrix[i][j] += v[i]*v[j]*scalar
        for matrix in matrices:
            nonnegative(matrix)
            count += 1
    check(strict > 0, "no descending energies exercised")
    print(f"PASS {count} exact matrix positivity tests with {strict} clipped entries")


def bins():
    # One coordinate with a constrained pair. The group may be sparse.
    count = 0
    for n, q, delta in product((47, 48, 97), (-4, 0, 5), (1, 2, 4)):
        rows = [p for p in range(-10, 11) if abs(q-p) <= 10 and (p+q) % 4]
        for p, r in combinations(rows, 2):
            if abs(p-r) > delta:
                continue
            for x, offset in product((0, 5, n-1), (-3, -1, 0, 2, 3)):
                y = (x+offset) % n
                phase = lambda j: exp(2j*pi*(j*x+(q-j)*y)/n)
                check(abs(phase(r)-phase(p)) <= 2*pi*delta*abs(offset)/n+1e-12,
                      "wrapped phase variation")
                check((p-(q-p))-(r-(q-r)) == 2*(p-r), "slope two")
                count += 1
    print(f"PASS {count} constrained frequency-bin tests including circular seams")


def eigenvalues(matrix):
    """Independent symmetric Jacobi diagonalization for small matrices."""
    a = [row[:] for row in matrix]
    size = len(a)
    pairs = list(combinations(range(size), 2))
    for _ in range(100*size**2):
        x, y = max(pairs, key=lambda pair: abs(a[pair[0]][pair[1]]))
        if abs(a[x][y]) < 1e-12:
            break
        theta = atan2(2*a[x][y], a[y][y]-a[x][x])/2
        c, s = cos(theta), sin(theta)
        for j in range(size):
            a[x][j], a[y][j] = (c*a[x][j]-s*a[y][j],
                                s*a[x][j]+c*a[y][j])
        for i in range(size):
            a[i][x], a[i][y] = (c*a[i][x]-s*a[i][y],
                                s*a[i][x]+c*a[i][y])
    else:
        raise ArithmeticError("Jacobi iteration failed")
    result = sorted((a[i][i] for i in range(size)), reverse=True)
    trace = sum(matrix[i][i] for i in range(size))
    check(abs(trace-sum(result)) < 1e-8, "Jacobi trace")
    check(abs(sum(x*x for x in result) -
              sum(x*x for row in matrix for x in row)) < 1e-6, "Jacobi norm")
    return result


def trim():
    count = 0
    for n, rank in product((7, 13, 19), (1, 2, 4)):
        # Arbitrarily large measured contributions of small rank. Take
        # coordinates adapted to the subspace this test will delete.
        a = [[sum(sin((i+1)*(k+1))*sin((j+1)*(k+1)) for k in range(n))/n
              + (30*n if i == j and i < rank else 0)
              for i in range(n)] for j in range(n)]
        spectrum = eigenvalues(a)
        after = eigenvalues([row[rank:] for row in a[rank:]])
        check(after[-1] > -1e-9, "positive compression")
        for j, value in enumerate(after):
            check(spectrum[j+rank] <= value+1e-9 and value <= spectrum[j]+1e-9,
                  "compression interlacing")
            count += 1
        for r in (rank, rank+1):
            check(sum(after[r:])-1e-9 <= sum(spectrum[r:]) <= sum(after)+1e-9,
                  "trim comparison")
            check(sum(spectrum) > 10*sum(after), "contamination too small")
    print(f"PASS {count} eigenvalue interlacings and 18 trimmed traces")


def phase_law():
    # X=[0,1], pi Lebesgue. Mixture of two exchangeable laws with this
    # marginal. One draws a single phase for the whole list. The other
    # independently resamples for each slot. The target x=1 has pi mass 0.
    count = 0
    for s, t, mix in product(range(2, 7), (1, 2, 5), (Q(0), Q(1, 3), Q(1))):
        # In slot j the atom of mass x has heat parameter (x/2)^j.
        # Multiplication by the selector x^l costs x^l in that slot.
        slots = range(1, s+1)
        target = Q(1, 2**(sum(slots)*t))

        def averaged(l, time):
            powers = [l+1+j*time for j in slots]
            prefactor = Q(1, 2**(sum(slots)*time))
            common = Q(1, sum(powers)+1)
            separate = Q(1)
            for a in powers:
                separate /= a+1
            return prefactor * (mix*common+(1-mix)*separate)

        errors = []
        for l in (2, 29, 997, 65537):
            den = averaged(l, 0)
            observed = averaged(l, t)/den
            check(den >= Q(1, l+2)**s, "selector Jensen bound")
            check(0 < observed < target, "selector controls")
            errors.append(1-observed/target)
            count += 1
        check(all(b < a for a, b in zip(errors, errors[1:])), "selector convergence")
        check(errors[-1] < Q(1, 500), "final selector error")
    print(f"PASS {count} exact exchangeable selectors including a null phase")


def support():
    count = 0
    for s, m in product((2, 3, 5, 7), (0, Q(1, 3), Q(3, 2))):
        for q in product((-4, 0, 2), repeat=3):
            boundary = sqrt((s*m)**2+sum(x*x for x in q))
            for radius in (0, 0.03, 0.2, 3):
                p = [[x/s+radius*cos(2*pi*j/s+i) for i, x in enumerate(q)]
                     for j in range(s)]
                for i, x in enumerate(q):
                    check(abs(sum(v[i] for v in p)-x) < 1e-11, "fixed momentum")
                energy = sum(sqrt(m**2+sum(x*x for x in v)) for v in p)
                check(energy+1e-10 >= boundary, "support inequality")
                if radius == 0:
                    check(abs(energy-boundary) < 1e-10, "limiting support")
                count += 1
    print(f"PASS {count} cone tests with fixed total momentum")


if __name__ == "__main__":
    thermal_clipping()
    bins()
    trim()
    phase_law()
    support()
