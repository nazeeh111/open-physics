"""Independent finite calculations for boxes.tex. Python 3.11+, stdlib only.

The discrete actions are controls, not continuum calculations. The walk
identities use exact integers. The printed scaled intervals are rounded
for readability and the assertions use rational inequalities.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, pi
from random import Random


def need(ok, why):
    if not ok:
        raise ArithmeticError(why)


def finite_boxes():
    # All four directions of a nondegenerate 4^4 Wilson torus.
    # Finite center subgroup {+1,-1} of SU(2), beta = log(2).
    # Multiplying each face weight by 2 gives 4 at +1 and 1 at -1.
    rng = Random(17592)
    N = 4
    V = N**4

    def step(v, d):
        q = N**d
        return v + q if (v // q) % N != N-1 else v - (N-1)*q

    def mask(v, i, j):
        return sum(1 << x for x in
                   (4*v+i, 4*step(v, i)+j, 4*step(v, j)+i, 4*v+j))

    faces = [mask(v, i, j) for v in range(V)
             for i in range(4) for j in range(i+1, 4)]
    need(len(set(faces)) == 6*V, 'face enumeration')
    masks = [[v for v in range(V) if all(
        (v // N**i) % 2 == s[i] for i in range(4))]
        for s in product((0, 1), repeat=4)]
    need(sorted(v for group in masks for v in group) == list(range(V)),
         'box offsets')
    # Every face uses links in at most one active unit box.
    for group in masks:
        for f in faces:
            need(sum(bool(f & (15 << (4*v))) for v in group) <= 1,
                 'boxes not conditionally independent')

    def matches(y, terms):
        return sum(1-((f & y).bit_count() & 1) for f in terms)

    trials = 0
    for group in masks:
        a, b = rng.sample(group, 2)
        u = rng.getrandbits(4*V)
        terms = [f for f in faces if f & (15 << (4*a) | 15 << (4*b))]
        initial = matches(u, terms)
        one = [matches(u ^ (x << (4*a)), terms) for x in range(16)]
        two = [matches(u ^ (x << (4*b)), terms) for x in range(16)]
        # Recompute all face contributions of two resampled stars.
        for x, y in product(range(16), repeat=2):
            r = matches(u ^ (x << (4*a)) ^ (y << (4*b)), terms)
            need(r + initial == one[x] + two[y], 'conditional product')
            trials += 1
    print('Four-dimensional center Wilson law, masks',len(masks),
          'faces',len(faces),'two-star ratios',trials)


def ring():
    # On a one-site spatial three-torus with the same center action
    # temporal links drop out. Each spatial loop is an independent
    # periodic Ising chain, with spatial plaquettes identically +1.
    # Use one chain with two temporal masks. Check the variational
    # formula in the full 256-dimensional L2 space of this chain.
    n = 8
    states = tuple(product((-1, 1), repeat=n))
    v = len(states)
    weights = [4**sum(x[i] == x[i-1] for i in range(n)) for x in states]
    Z = sum(weights)
    parts = []
    for d in (0, 1):
        groups = {}
        for i, x in enumerate(states):
            groups.setdefault(x[d::2], []).append(i)
        parts.append(tuple(groups.values()))

    def inner(x, y):
        return Q(sum(a*b*w for a, b, w in zip(x, y, weights)), Z)

    def scale(a, x):
        return [a*b for b in x]

    def plus(x, y):
        return [a+b for a, b in zip(x, y)]

    def sub(x, y):
        return [a-b for a, b in zip(x, y)]

    def B(d, x):
        y = [0]*v
        for block in parts[d]:
            t = Q(sum(x[i]*weights[i] for i in block),
                  sum(weights[i] for i in block))
            for i in block:
                y[i] = t
        return y

    def K(x):
        return scale(Q(1,2), plus(B(0,x), B(1,x)))

    def L(x):
        return sub(x, K(x))

    def D(x):
        return [sub(x, B(d,x)) for d in range(2)]

    def adjoint(z):
        return scale(Q(1,2), plus(sub(z[0], B(0,z[0])),sub(z[1], B(1,z[1]))))

    def norm2(z):
        return Q(inner(z[0],z[0])+inner(z[1],z[1]),2)

    def A(z):
        return L(L(adjoint(z)))

    def Astar(x):
        return D(L(L(x)))

    def power(op, x, r):
        for _ in range(r):
            x = op(x)
        return x

    f = [x[0] for x in states]
    g = [x[4] for x in states]
    need(adjoint(D(f)) == L(f), 'residual Gram operator')
    need(A(Astar(f)) == power(L,f,5), 'fifth power')
    # A single parity update can propagate by one site. Conditioned on
    # the other parity the selected sites are independent even if adjacent
    # to the next observed site. The first loss occurs one step after contact.
    for i in range(5):
        for j in range(5-i):
            need(inner(power(K,f,i),power(K,g,j)) == inner(f,g), 'propagation')
    loss = inner(f,g) - inner(power(K,f,5),g)
    cost_g = inner(g,L(g))
    need(loss == 2*Q(15,68)**4 * cost_g > 0, 'first nonzero loss')
    M = 3

    def normal(x):
        return plus(x,scale(M**5,power(L,x,5)))

    # Conjugate gradients terminate in exact arithmetic.
    u, r, d = [0]*v, f, f
    for it in range(1,v+1):
        b = normal(d)
        alpha = inner(r,r)/inner(d,b)
        u = plus(u,scale(alpha,d))
        s = sub(r,scale(alpha,b))
        if inner(s,s) == 0:
            break
        d = plus(s,scale(inner(s,s)/inner(r,r),d))
        r = s
    need(normal(u) == f, 'exact solve')
    z0 = [scale(M**5,x) for x in Astar(u)]

    def cost(z):
        w = sub(f,A(z))
        return M**4*inner(w,w)+norm2(z)/M

    val = M**4*inner(u,f)
    need(cost(z0) == val, 'trial optimum')
    for z in ([f,g],[g,g],D(f),D(g),z0):
        h = [sub(b,c) for b,c in zip(z,z0)]
        need(cost(z) == val + M**4*inner(A(h),A(h)) + norm2(h)/M,
             'square completion')
    need(power(L,f,4) != A(Astar(f)), 'wrong power undetected')
    print('Wilson loop ring',v,'states, exact normal equation iterations',it,
          'minimum',round(float(val),8),'first exact decrease at step 5')


def multipliers():
    trials = 0
    for M in (1,2,3,4,7,8,12,16,31,41,72):
        for j in range(2*M+1):
            x = Q(j,2*M)
            B = Q(M**4,1+(M*x)**5)
            S = sum((i+1)**4 * (1-x)**(2*i) for i in range(M))/M
            need(B <= 10240*S and S <= 48*B, 'multipliers')
            trials += 1
    print('Exact multiplier checks',trials)
    M = 10**5
    alpha = Q(1,M**4)
    score = M**4*(alpha+(1-alpha)/(1+M**5))
    need(alpha < Q(1,10**18) and 1 < score < 1+Q(1,10**4),
         'rare component')
    print('Rare squared norm',alpha,'cost',round(float(score),8))


@cache
def R(j):
    """Return probability after 2*j steps of the simple walk on Z^4."""
    c = comb(2*j,j)
    a = total = c
    for ell in range(j):
        m = j-ell
        a, rem = divmod(a*m**3*(2*ell+1),(ell+1)**3*(2*m-1))
        need(not rem,'walk recursion')
        total += a
    return Q(c*total,8**(2*j))


def gaussian():
    # Direct walks for small lengths independent of the binomial formula.
    zero = (0,0,0,0)
    p = {zero:1}
    for i in range(1,13):
        q = {}
        for x, count in p.items():
            for j, d in product(range(4), (-1,1)):
                y = x[:j]+(x[j]+d,)+x[j+1:]
                q[y] = q.get(y,0)+count
        p = q
        if i % 2 == 0:
            need(R(i//2) == Q(p[zero],8**i), 'independent walk count')

    for k in (64,512,4096):
        r = R(2*k)
        b = R(2*k+1)
        # Exact rational enclosure for k^4 ||K^k f||^2.
        lo = (k*k*max(0,r-20*(r-b))/8)**2
        hi = (k*k*r/8)**2
        need(0 < lo <= hi, 'walk bounds')
        print('k',k,'scaled bounds (rounded)',format(float(lo),'.10g'),
              format(float(hi),'.10g'))
    need(Q(39,10**6)<lo<=hi<Q(41,10**6),'large-k calibration')
    print('Gaussian limiting coefficient (rounded)',format(1/(256*pi**4),'.10g'))


if __name__ == '__main__':
    finite_boxes()
    ring()
    multipliers()
    gaussian()
