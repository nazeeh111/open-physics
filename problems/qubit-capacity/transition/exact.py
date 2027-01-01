"""Exact arithmetic for the three-qubit, four-observable test.

Run python3 -I -B exact.py with assertions enabled. All reported inequalities
use rational arithmetic. The angle bound uses the alternating series on
[0,1/2], Machin's identity, and integer lower and upper square roots.
"""
from fractions import Fraction as Q
from math import isqrt
from itertools import product

NOISE = Q("0.2214489")
EXPONENT = Q("0.00886863")
WIDTH = Q(1, 10**12)

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Even indices precede odd indices, in the orders 000,011,101,110
# and 001,010,100,111. Within these rows and columns R has five orbits.

def observable(s, a, b, c, d, e):
    block = ((a, a, a, b), (c, c, d, e), (c, d, c, e), (d, c, c, e))
    even, odd = (0, 3, 5, 6), (1, 2, 4, 7)
    A = [[Q(0) for _ in range(8)] for _ in range(8)]
    for x, row in zip(even, block):
        for y, value in zip(odd, row):
            A[x][y] = Q(value, 10**6)
            A[y][x] = s*A[x][y]
    return A

# Position observables H and momentum observables iW.
H = (observable(1, 168746, -116857, 870772, -162474, 1000000),
     observable(1, 1000000, 0, 0, 0, 0))
W = (observable(-1, 289161, -123235, -1000000, 122006, 920356),
     observable(-1, 451834, -84932, 360335, -821407, 1000000))
u = (0, 1000000, 1000000, 0, 1000000, 0, 0, 92039)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def action(A):
    return [dot(row, u) for row in A]


def det(A):
    return A[0][0]*A[1][1] - A[0][1]*A[1][0]


def channel(A, q):
    t = 1 - Q(4, 3)*q
    for bit in (1, 2, 4):
        A = [[t*A[i][j] if (i ^ j) & bit else
              ((1+t)*A[i][j]+(1-t)*A[i ^ bit][j ^ bit])/2
              for j in range(8)] for i in range(8)]
    return A


def forms(q):
    rho = channel([[x*y for y in u] for x in u], q)
    def block(left, right):
        def entry(A, B):
            x = action(channel(A, q))
            y = action(channel(B, q))
            assert dot(x, u) == dot(y, u) == 0
            scale = Q(2, dot(u, u))
            out = sum(dot(row, Arow)*b for Arow, Brow in zip(A, B)
                      for row, b in zip(rho, Brow))
            return scale*out, scale*dot(x, y)
        return [[entry(A, B) for B in right] for A in left]
    pairs = block(H, W)
    C, D = ([[pair[i] for pair in row] for row in pairs] for i in (0, 1))
    def noise(matrices):
        N = [[x-y for x, y in row] for row in block(matrices, matrices)]
        assert N[0][1] == N[1][0] and N[0][0] > 0 and det(N) > 0
        return N
    return C, D, noise(H), noise(W)


def atan(x):
    assert 0 <= x <= Q(1, 2)
    v = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(16))
    return v, v+x**33/33


def angle(e_over_n, lam):
    assert 0 < e_over_n < 1 and 0 < lam < 1
    z2 = 1/e_over_n - 1
    scale = 10**30
    i = isqrt(scale**2*z2.numerator//z2.denominator)
    zlo, zhi = Q(i, scale), Q(i+1, scale)
    c = lam/(1-lam+z2)
    pi2lo = 8*atan(Q(1, 5))[0] - 2*atan(Q(1, 239))[1]
    pi2hi = 8*atan(Q(1, 5))[1] - 2*atan(Q(1, 239))[0]
    assert pi2lo > atan(zhi)[1]
    lo = Q((c*zlo*scale)//1, scale)
    hi = Q(-((-c*zhi*scale)//1), scale)
    return (atan(lo)[0]/(pi2hi-atan(zlo)[0]),
            atan(hi)[1]/(pi2lo-atan(zhi)[1]))


def assess(q):
    C, D, Nq, Np = forms(q)
    assert det(D) != 0 and det(C) != 0
    n = Nq[0][0]
    def dual(v):
        x, y = v
        return (x*x*Np[1][1]-2*x*y*Np[0][1]+y*y*Np[0][0])/det(Np)
    e = dual(D[0])
    t = dual([a+b for a, b in zip(C[0], D[0])])
    lam = 2*n/(n+t)
    result = angle(e/n, lam)
    # Negative control. Use only the first momentum direction.
    e1 = D[0][0]**2/Np[0][0]
    t1 = (D[0][0]+C[0][0])**2/Np[0][0]
    reduced = angle(e1/n, 2*n/(n+t1))
    assert result[1] < reduced[0]
    return e/n, lam, result, reduced


def enclosure(bounds, digits=16):
    scale = 10**digits
    def fmt(i):
        return f'{i//scale}.{i%scale:0{digits}}'
    lower, upper = bounds
    return '['+fmt((lower*scale)//1)+', '+fmt(-((-upper*scale)//1))+']'


# Independent check by conjugating the input with all Pauli words.

def pauli_grams(q):
    # Ignore global phases on X^x Z^z. The y-axis error is XZ up to i.
    moments = [[Q(0)]*4 for _ in range(4)]
    pull = [[Q(0)]*8 for _ in range(4)]
    mass = Q(0)
    for x, z in product(range(8), repeat=2):
        weight = (x | z).bit_count()
        prob = (q/3)**weight * (1-q)**(3-weight)
        mass += prob
        signs = [(-1)**(z & i).bit_count() for i in range(8)]
        err = [u[i ^ x]*signs[i ^ x] for i in range(8)]
        cols = [[dot(row, err) for row in A] for A in H+W]
        for a, col in enumerate(cols):
            for i in range(8):
                pull[a][i] += prob*signs[i]*col[i ^ x]
            for b, other in enumerate(cols):
                moments[a][b] += prob*dot(col, other)
    assert mass == 1
    assert all(dot(u, v) == 0 for v in pull)
    scale = Q(2, dot(u, u))
    def gram(i, j):
        return scale*moments[i][j]
    def tangent(i, j):
        return scale*dot(pull[i], pull[j])
    def noise(i, j):
        return gram(i, j)-tangent(i, j)
    def part(f, i, j):
        return [[f(i+r, j+c) for c in range(2)] for r in range(2)]
    return part(gram, 0, 2), part(tangent, 0, 2), part(noise, 0, 0), part(noise, 2, 2)


# Independent evaluation of the finite-width Gaussian integrals.

def transpose(A):
    return tuple(zip(*A))


def add(A, B):
    return [[a+b for a, b in zip(x, y)] for x, y in zip(A, B)]


def scale(A, c):
    return [[a*c for a in x] for x in A]


def mul(A, B):
    return [[sum(a*b for a, b in zip(x, y)) for y in transpose(B)] for x in A]


def inverse(A):
    ((a, b), (c, d)) = A
    return scale([[d, -b], [-c, a]], 1/det(A))


def diagonalize(A):
    # Leading pivots certify positive definiteness and multiply to det(A).
    product = Q(1)
    while A:
        a = A[0][0]
        assert a > 0
        product *= a
        A = [[row[j] - row[0]*A[0][j]/a for j in range(1, len(A))]
             for row in A[1:]]
    return product


def gaussian_data(q, eps, delta, phase=1):
    C, D, Nq, Np = forms(q)
    B = inverse(D)
    C = mul(C, B)
    Yq = add(Nq, [[0, 0], [0, 1/eps]])
    Yp = add(mul(transpose(B), mul(Np, B)), [[0, 0], [0, eps]])
    # Remaining variables (eta_1, eta_2, y_1, y_2, x).
    eta, y = [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0]], [[0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
    x = [[0, 0, 0, 0, 1]]
    xp = [[-1, 0, 0, 0, 1]]
    midpoint = [[-Q(1, 2), 0, 0, 0, 1], [0, 0, 0, 0, 0]]
    F = add(midpoint, scale(y, -phase))
    # Integrating exp(-xi^T Yq xi/4 + i xi^T F v) adds 2 F^T Yq^-1 F.
    base = add(scale(mul(transpose(F), mul(inverse(Yq), F)), 2),
               scale(mul(transpose(eta), mul(Yp, eta)), Q(1, 2)))
    shift = scale(mul(C, eta), Q(1, 2))
    yn, yp = add(y, scale(shift, -1)), add(y, shift)
    def gram(A):
        return mul(transpose(A), A)
    def kernel(left, right):
        K = add(add(base, scale(gram(yn), left)), scale(gram(yp), right))
        def evaluate(z, w):
            return diagonalize(add(add(K, scale(gram(x), z)), scale(gram(xp), w)))
        return evaluate
    def bracket(width):
        f = kernel(width, width)
        c = f(0, 0)
        b = f(1, 0)-c
        assert b == f(0, 1)-c
        a = f(1, 1)-c-2*b
        assert min(a, b, c) > 0
        assert f(3, 5) == 15*a+8*b+c
        return a, b, c
    P = bracket(delta)
    R = bracket(1/delta)
    m = kernel(1/delta, delta)
    b = m(0, delta)
    a = m(1, delta)-b
    assert a > 0 and b > 0 and m(3, delta) == 3*a+b
    return P, R, b/a


def finite(q, eps, delta):
    P, R, k = gaussian_data(q, eps, delta)
    A, B, C = P
    D, E, F = R
    # For both denominator polynomials solve a*t0 - 2*b*a0 + c = 0.
    a0 = (A*F-D*C)/(2*(A*E-D*B))
    t0 = (2*B*a0-C)/A
    assert D*t0-2*E*a0+F == 0
    assert A*a0 > B and E > D*a0 and a0 > k > 0 and t0 > a0*a0
    y = t0-a0*a0
    scale = 10**35
    ix = isqrt(scale**2*y.numerator//y.denominator)
    dlo, dhi = Q(ix, scale), Q(ix+1, scale)
    def arc(c):
        lo = Q((scale*c*dlo)//1, scale)
        hi = Q(-((-scale*c*dhi)//1), scale)
        return atan(lo)[0], atan(hi)[1]
    al, ah = arc(A/(A*a0-B))
    bl, bh = arc(D/(E-D*a0))
    gl, gh = arc(1/(a0-k))
    pl = 16*atan(Q(1, 5))[0] - 4*atan(Q(1, 239))[1]
    ph = 16*atan(Q(1, 5))[1] - 4*atan(Q(1, 239))[0]
    assert 2*gl-ah > 0 and pl-bh-ah > 0
    return (2*gl-ah)/(ph-bl-al), (2*gh-al)/(pl-bh-ah)


def check_phase(noise, width):
    # Reversing the midpoint phase leaves the two costs unchanged.
    # It invalidates the required k < a0 condition on the amplitude.
    p, r, correct = gaussian_data(noise, width, width)
    wrong_p, wrong_r, wrong = gaussian_data(noise, width, width, phase=-1)
    assert (p, r) == (wrong_p, wrong_r)
    a, b, c = p
    d, e, f = r
    a0 = (a*f-d*c)/(2*(a*e-d*b))
    assert correct < a0 < wrong


def figure_values():
    # Sample points for the two curves. The ordinate is in millionths.
    for i in (1, 3, 5, 7, 9):
        noise = Q(2214480+i, 10**7)
        _, _, both, reduced = assess(noise)
        def tenth(pair):
            y = [round(p*10**7) for p in pair]
            assert y[0] == y[1]
            return y[0]
        yield (i, tenth(both), tenth(reduced))


if __name__ == '__main__':
    c, d, nq, np_ = pauli_grams(Q(0))
    assert c == d and nq == np_ == [[0, 0], [0, 0]]
    for q in [NOISE, Q(4873, 20000), Q(1, 4)]:
        assert forms(q) == pauli_grams(q)
    print('All four matrices agree with 64 Pauli actions at three noise values.')
    a2, lam, both, reduced = assess(NOISE)
    bound = finite(NOISE, WIDTH, WIDTH)
    print('q', NOISE, 's', EXPONENT, 'widths', WIDTH)
    print('e/n', enclosure((a2, a2)), 'lambda', enclosure((lam, lam)))
    print('asymptotic angular ratio', enclosure(both, 18))
    print('finite-width angular ratio', enclosure(bound, 18))
    print('first momentum alone', enclosure(reduced))
    assert both[1] < EXPONENT < reduced[0]
    assert bound[1] < EXPONENT
    assert abs(both[0]-bound[1]) < Q(1, 10**9)
    check_phase(NOISE, WIDTH)
    print("Reversing the midpoint phase fails the angular condition.")
    points = list(figure_values())
    assert points == [(1, 88046, 88503), (3, 88206, 88665), (5, 88367, 88826),
                      (7, 88527, 88986), (9, 88686, 89147)]
    print("Figure coordinates in units of 10^-7:", points)
    print('All exact checks passed.')
