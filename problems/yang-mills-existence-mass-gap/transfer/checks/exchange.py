"""Exact tests for the half-period comparison. Python 3.11+, no dependencies.

Cases are finite controls. No mixing estimate is inferred from a test.
"""
from fractions import Fraction
from itertools import product


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def dot(A, B):
    columns = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in A]


def spin(s):
    """One of two Ising factors of Z2 Wilson with two one-site spectators."""
    states = list(product((0, 1), repeat=s))
    one = {a: i for i, a in enumerate(states)}
    shift = [one[a[s//2:]+a[:s//2]] for a in states]
    check(all(shift[shift[i]] == i for i in range(len(states))), 'involution')
    def weight(a, b):
        return 2**sum(x == y for x, y in zip(a, b))
    diag = [weight(x, x[1:]+x[:1]) for x in states]
    matrix = [[weight(x, y)*diag[j] for j, y in enumerate(states)] for x in states]
    return matrix, shift


def wilson():
    # t,s = 4,6; the shifted quotient also has t,s = 3,8.
    # With spectators of length 1 the 23 plaquette is constant, each
    # 02/12 or 03/13 pair gives an Ising field. The remaining 2D Z2
    # gauge factor is the same for both tori by the closed-surface sum.
    M, u = spin(6)
    D = dot(M, M)
    n = range(len(u))
    J = [[D[i][j]*D[j][i] for j in n] for i in n]
    ordinary = sum(map(sum, J))
    shifted = sum(D[i][j]*D[j][u[i]] for i in n for j in n)
    N, v = spin(8)
    # N is 256 by 256; only the translated diagonal of N^3 is needed.
    other = sum(z*N[j][v[i]] for i, row in enumerate(dot(N, N))
                for j, z in enumerate(row))
    check(0 < shifted == other < ordinary, 'exchange of generators')
    cost = sum(abs(J[i][j]-J[u[i]][j]) for i in n for j in n)
    check(2*(ordinary-shifted) <= cost, 'affinity and variation')
    # Match the same ratio using the square-root product. The unsymmetric
    # matrix M is similar to a symmetric transfer by a diagonal conjugacy.
    for i in n:
        for j in n:
            check(J[i][j]*J[u[i]][j] == (D[i][j]*D[j][u[i]])**2, 'root')
    print('Ising factor, shifted traces agree on 4 by 6 and 3 by 8', shifted)
    print('Z2 Wilson on 4 by 6 by 1 by 1, relative change',
          1-Fraction(shifted, ordinary)**2)


# Unit quaternions are represented by integer multiples, with positive
# scaling immaterial. A positive real quaternion represents the identity.
def mul(q, r):
    a, b, c, d = q
    e, f, g, h = r
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g+c*e+d*f-b*h, a*h+d*e+b*g-c*f)


def inv(q):
    a, b, c, d = q
    return a, -b, -c, -d


def identity(q):
    return q[0] > 0 and q[1:] == (0, 0, 0)


def gauge(k):
    # Rational points by stereographic projection.
    x, y, z = 3*k+7, (k*k+5) % 101, (k**3+17) % 73
    m = x*x+y*y+z*z
    return 97**2-m, 194*x, 194*y, 194*z


def geometry(L):
    for i, j in product(range(L), repeat=2):
        k = i*L+j
        yield k, ((i+1) % L)*L+j, int(i+1 == L), 0
        yield k, i*L+(j+1) % L, 0, int(j+1 == L)


def pack(bits):
    return sum(y << k for k, y in enumerate(bits))


def observe(L, h):
    def G(x, height, sheet):
        return gauge(1+4*x+2*height+sheet)
    def vertical(x, i):
        return mul(G(x, 0, i), inv(G(x, 1, i)))
    def ordered(x, p):
        a, b = p
        return (b, a) if x % 3 == 1 else (a, b)
    result = []
    for u, v, a, b in geometry(L):
        twist = a*h ^ b
        def horizontal(z, i):
            return mul(G(u, z, i), inv(G(v, z, i ^ twist)))
        links = [
            [horizontal(0, i) for i in range(2)],
            ordered(v, [vertical(v, i) for i in range(2)]),
            [inv(horizontal(1, i)) for i in range(2)],
            ordered(u, [inv(vertical(u, i)) for i in range(2)])
        ]
        pairs = []
        for c, d, e, f in product(range(2), repeat=4):
            if identity(mul(mul(links[0][c], links[1][d]), mul(links[2][e], links[3][f]))):
                pairs.append((d, f))
        check(sorted(pairs) in ([(0, 0), (1, 1)], [(0, 1), (1, 0)]), 'two lifts only')
        result.append(pairs[0][0] ^ pairs[0][1])
    return pack(result)


def decoding():
    # Each fixture is a flat SU(2) field. Only two adjacent layers
    # enter, so the remaining vertices may be filled with arbitrary gauges.
    L = 4
    edges = list(geometry(L))
    size = len(edges)
    shifts = [pack([a*h ^ b*k for _, _, a, b in edges])
              for h, k in product(range(2), repeat=2)]
    gradients = {pack([((i >> u) ^ (i >> v)) & 1 for u, v, _, _ in edges])
                 for i in range(2**(L*L-1))}
    check(len(gradients) == 2**15, 'rank of exact assignments')
    def origin(r):
        return [j for j, s in enumerate(shifts) if r ^ s in gradients]
    for j, s in enumerate(shifts):
        check(origin(s) == [j], 'flat sectors')
        if j:
            check(min((s ^ z).bit_count() for z in gradients) >= L, 'distance')
    for h in (0, 1):
        r = observe(L, h)
        check(origin(r) == [2*h+1], 'monodromy')
        for e in range(size):
            hits = [j for i in range(size) for j in origin(r ^ (1 << e) ^ (1 << i))]
            check(hits == [2*h+1], 'one bit recovery')
        # A shortest wrong circuit can tie at exactly half its length.
        short = shifts[2]
        check(short.bit_count() == 4, 'short circuit')
        indices = [i for i in range(size) if short & (1 << i)]
        error = (1 << indices[0]) | (1 << indices[1])
        check(min((error ^ z).bit_count() for z in gradients) == 2, 'true cost')
        check(min((error ^ short ^ z).bit_count() for z in gradients) == 2, 'tie')
    print('Flat SU(2), both covers recovered from 32 squares each')
    print('All 64 single-edge errors corrected; a half-circuit tie verified')


if __name__ == '__main__':
    wilson()
    decoding()
