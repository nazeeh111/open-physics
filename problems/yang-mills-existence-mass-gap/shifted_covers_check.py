"""Integer controls for Shifted Wilson pressures at arbitrary real displacements.

All calculations are finite.  The Wilson checks use transverse periods
of one step.  No spectral gap or continuum conclusion is tested here.
"""

from functools import lru_cache
from itertools import product
from random import Random


def multiply(a, b):
    bt = list(zip(*b))
    return [[sum(u * v for u, v in zip(r, c)) for c in bt] for r in a]


def power(a, n):
    out = [[int(i == j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n):
        out = multiply(out, a)
    return out


def matrix_check(seed, j):
    rng = Random(seed)
    nx, ny = 2, 3
    A, B = range(2), range(2)
    perm = rng.choice([0, 1])
    # Each K(a,b) is positive semidefinite, so E is as well.
    def make(n):
        u = {(a, b): [rng.randrange(-2, 4) for _ in range(n)]
             for a in A for b in B}
        return {ab: [[r*s for s in w] for r in w] for ab, w in u.items()}

    minus, plus = make(nx), make(ny)
    states = list(product(range(nx), range(ny), product(A, repeat=j)))
    def entry(p, q):
        x, y, a = p
        r, s, c = q
        if a[1:] != c[:-1]:
            return 0
        return sum(minus[a[0], b][x][r] * plus[c[-1] ^ perm, b][y][s]
                   for b in B)

    R = [[entry(p, q) for q in states] for p in states]
    lists = list(product(A, repeat=j))
    bs = list(product(B, repeat=j))
    def blocked(tensor, mask):
        data = {}
        for a in lists:
            for b in bs:
                K = tensor[a[0] ^ mask, b[0]]
                for i in range(1, j):
                    K = multiply(K, tensor[a[i] ^ mask, b[i]])
                data[a, b] = K
        return data

    def gram(k, n):
        pairs = list(product(range(n), repeat=2))
        return [[sum(m[x][r] * m[y][s] for m in k.values())
                 for r, s in pairs] for x, y in pairs]

    low, high = blocked(minus, 0), blocked(plus, perm)
    assert gram(low, nx) == power(gram(minus, nx), j)
    assert gram(high, ny) == power(gram(plus, ny), j)
    direct = [[sum(low[a, b][x][r] * high[c, b][y][s] for b in bs)
               for r, s, c in states] for x, y, a in states]
    assert power(R, j) == direct
    # Cyclic direct sewing with a shared b sum and shifted upper row.
    n = 5
    def trace(m):
        return sum(row[i] for i, row in enumerate(m))

    joint = {(a, c): [[sum(minus[a, b][x][r] * plus[c ^ perm, b][y][s]
                             for b in B)
                        for r, s in product(range(nx), range(ny))]
                       for x, y in product(range(nx), range(ny))]
             for a in A for c in A}
    value = 0
    for a in product(A, repeat=n):
        M = joint[a[0], a[j]]
        for i in range(1, n):
            M = multiply(M, joint[a[i], a[(i+j) % n]])
        value += trace(M)
    assert trace(power(R, n)) == value


@lru_cache(None)
def spin(t, n, j):
    """Twisted Ising numerator for t by n with axial time twist j.

    A bit column has t sites. Each like-spin bond has integer weight 2,
    the other bonds weight 1. The Haar-normalized value divides by 8^(tn).
    """
    states = range(1 << (t + max(j-1, 0)))
    cols = range(1 << t)
    mask = (1 << t) - 1
    transitions = []
    for state in states:
        old = state & mask
        past = ((state >> t) << 1) | (old & 1)
        top = (past >> (j-1)) & 1 if j else 0
        keep = (past & ((1 << max(j-1, 0)) - 1)) << t
        row = []
        for col in cols:
            above = (col >> 1) | ((top if j else col & 1) << (t-1))
            diff = (old ^ col).bit_count() + (col ^ above).bit_count()
            row.append((keep | col, 2*t - diff))
        transitions.append(row)
    total = 0
    for start in states:
        paths = [int(i == start) for i in states]
        for _ in range(n):
            updated = [0] * len(states)
            for w, row in zip(paths, transitions):
                if w:
                    for b, k in row:
                        updated[b] += w << k
            paths = updated
        total += paths[start]
    return total


def wilson(t, n, j=0):
    """Z2 Wilson on t by n by 1 by 1, denominator 256^(tn).

    Take beta=log(2)/2 and the sign representation.  Two transverse
    fields become independent Ising spins. The remaining 2D gauge factor
    is (3^(tn)+1)/4^(tn) by the empty and full character surfaces.
    """
    return (3**(t*n) + 1) * spin(t, n, j)**2


def brute_links(t, n, j):
    def move(i, direction):
        s, x = divmod(i, n)
        if direction == 0:
            return i + n if s + 1 < t else (x-j) % n
        if direction == 1:
            return s*n + (x+1) % n
        return i

    def link(i, d):
        return 1 << (4*i + d)

    cells = range(t*n)
    plaquettes = [link(i, a) ^ link(move(i, a), b)
                  ^ link(move(i, b), a) ^ link(i, b)
                  for i in cells for a in range(4) for b in range(a)]
    return sum(1 << sum(1 - ((p & links).bit_count() % 2)
                        for p in plaquettes)
               for links in range(1 << (4*t*n)))


def pressure(t, n, j):
    d, lo, hi = j//2, t//2, (t+1)//2
    assert t >= 2 and j >= 4 and n > 6*j
    # Cross multiplication of the logarithmic bound before logs.
    # Common Haar denominators cancel by the volume identity.
    assert t*n*n*j*d == j*n*t*(n-6*j)*d + d*2*(lo+hi)*3*n*j*j
    lhs = wilson(t, n, j)**(n*j*d)
    rhs = wilson(j, n)**(t*(n-6*j)*d)
    rhs *= (wilson(d, 2*lo) * wilson(d, 2*hi))**(3*n*j*j)
    assert 0 < lhs < rhs
    assert wilson(t, n, j) < wilson(t, n)


def atom():
    # Positive characteristic on the three-dimensional 4-torus.
    # Its values on nonzero differences in {0,2}^3 vanish exactly.
    weights = (2, 1, 0, 1)
    grid = list(product(range(4), repeat=3))
    law = {(x, y, z): weights[x]*weights[y]*weights[z] for x, y, z in grid}
    sites = list(product((0, 2), repeat=3))
    for q in grid:
        integral = 0
        for p in grid:
            total = sum((-1)**(sum(a*(b-c) for a, b, c in zip(s, p, q))//2)
                        for s in sites)
            integral += law[p]*total**2
        assert law[q]*len(sites)**2 <= integral == sum(law.values())*len(sites)
    assert max(law.values()) * len(sites) == sum(law.values())


def main():
    for j in (1, 2, 3):
        for seed in range(4):
            matrix_check(11 + seed, j)
    for j in (0, 1):
        assert brute_links(2, 2, j) == wilson(2, 2, j) * 4**4
    for t, j, n in ((2, 3, 5), (3, 2, 7), (3, 4, 5), (2, 4, 7)):
        # On the j-fold cover, rotate x and time. j need not divide n.
        assert wilson(t, j*n, j) == wilson(j, n*t, t)
    cases = [(2, 25, 4), (3, 26, 4), (3, 31, 5), (4, 27, 4)]
    for t, n, j in cases:
        pressure(t, n, j)
    atom()
    print("12 exact mixed tensor cases, 2 full link enumerations, 4 Wilson covers")
    print("4 strict integer pressure tests with transverse periods one, 64 atom tests")


if __name__ == "__main__":
    main()
