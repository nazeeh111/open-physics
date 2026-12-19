"""Rational checks on the rank-three example, its white noise version and a control.

Pairs (a,b) represent a+b*omega with omega^2+omega+1=0.
Throughout, matrices have integer entries in this representation
and the positive common scalar denominator is tracked separately.
"""

from fractions import Fraction as F
from itertools import product

ZERO = (0, 0)
SCALE = 2**74


def require(check, reason):
    if not check:
        raise ValueError(reason)


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def times(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c - b * d


def conj(z):
    a, b = z
    return a - b, -b


def smul(n, z):
    return n * z[0], n * z[1]


def total(items):
    value = ZERO
    for z in items:
        value = add(value, z)
    return value


def matrix(n, fn):
    return [[fn(i, j) for j in range(n)] for i in range(n)]


def identity(n):
    return matrix(n, lambda i, j: (int(i == j), 0))


def adj(a):
    return matrix(len(a), lambda i, j: conj(a[j][i]))


def mul(a, b):
    n = len(a)
    return matrix(n, lambda i, j: total(times(a[i][k], b[k][j]) for k in range(n)))


def lin(*terms):
    return matrix(
        len(terms[0][1]), lambda i, j: total(smul(c, a[i][j]) for c, a in terms)
    )


def kron(a, b):
    k = len(b)
    return matrix(len(a) * k, lambda i, j: times(a[i // k][j // k], b[i % k][j % k]))


def trace(a):
    x, y = total(row[i] for i, row in enumerate(a))
    require(y == 0, "nonreal trace")
    return x


def bases(m, n):
    z = [matrix(m, lambda i, j, k=k: (m * int(i == j == k), 0)) for k in range(m)]
    powers = [(1, 0), (-1, 0)] if m == 2 else [(1, 0), (0, 1), (-1, -1)]
    x = [matrix(m, lambda i, j, k=k: powers[k * (i - j) % m]) for k in range(m)]
    for group in (z, x):
        require(lin(*[(1, p) for p in group]) == lin((m, identity(m))), "sum")
        for p in group:
            require(
                adj(p) == p and trace(p) == m and mul(p, p) == lin((m, p)),
                "rank-one projector",
            )
    for p, q in product(z, x):
        require(trace(mul(p, q)) == m, "basis overlap")
    require(m * n == 6, "dimensions")
    return z, x


def coefficients(a):
    # Nonnegative elementary symmetric functions exclude negative roots.
    n = len(a)
    powers = [0]
    p = identity(n)
    elementary = [1]
    for j in range(1, n + 1):
        p = mul(p, a)
        powers.append(trace(p))
        c = sum(
            (-1) ** (k - 1) * elementary[j - k] * powers[k] for k in range(1, j + 1)
        )
        q, r = divmod(c, j)
        require(not r and q >= 0, "elementary symmetric function")
        elementary.append(q)
    return elementary


def spectrum(a, d, n):
    """Bracket each nonzero eigenvalue of a/d by an exact sign change."""
    require(adj(a) == a and trace(a) == d, "density operator")
    e = coefficients(a)
    require(e[n] > 0 and not any(e[n+1:]), "wrong nullity")

    def value(p):
        s = 1
        for k in range(1, n+1):
            s = s*(d*p) + e[k]*(-SCALE)**k
        return s

    roots = []
    for i in range(256):
        l, r = i*(SCALE//256), (i+1)*(SCALE//256)
        w = value(l)
        if w * value(r) < 0:
            while r-l > 1:
                m = (l+r)//2
                if w * value(m) > 0:
                    l = m
                else:
                    r = m
            require(l > 0 and value(l)*value(r) <= 0, "sign change")
            roots.append((F(l, SCALE), F(r, SCALE)))
    require(len(roots) == n and all(roots[i][1] < roots[i+1][0]
                                    for i in range(n-1)), "root count")
    return roots + [(F(0), F(0))]*(len(a)-n)


def local_log(t, n=24):
    require(1 <= t <= 2, "range")
    y = (t-1)/(t+1)
    a = 2*sum(y**(2*j+1)/(2*j+1) for j in range(n))
    return a, a+2*y**(2*n+1)/((1-y*y)*(2*n+1))


LOG = local_log(F(2))


def minus_log(t):
    require(0 < t <= 1, "positive argument")
    k = 0
    while t < 1:
        k += 1
        t *= 2
    a, b = local_log(t)
    return k*LOG[0]-b, k*LOG[1]-a


def entropy(law):
    lo = hi = 0
    for p, q in law:
        require(0 <= p <= q <= 1, "probability range")
        if q:
            lo += (SCALE*p*minus_log(q)[0])//1
            hi += -((-SCALE*q*minus_log(p)[1])//1)
    return F(lo, SCALE), F(hi, SCALE)


def exact(p):
    return entropy((x, x) for x in p)


def add_signed(*terms):
    lo = hi = F(0)
    for s, (a, b) in terms:
        lo += s*(a if s > 0 else b)
        hi += s*(b if s > 0 else a)
    return lo, hi


def shift(roots, t):
    u = t/len(roots)
    return [((1-t)*a+u, (1-t)*b+u) for a, b in roots]


def example():
    z,x = bases(2,3)
    q,r = bases(3,2)
    v = [ZERO, (1,0), (0,2)]
    rec = matrix(3, lambda i,j: times(v[i],conj(v[j])))
    tilt = matrix(2, lambda i,j: ((1,-3)[i]*(1,-3)[j],0))
    a = lin((35,kron(x[0],r[0])), (40,kron(z[0],q[0])), (3,kron(tilt,rec)))
    d = 600
    alpha = matrix(2, lambda i,j: total(a[3*i+k][3*j+k] for k in range(3)))
    tau = matrix(3, lambda i,j: add(a[i][j],a[3+i][3+j]))
    ra, rb, rab = spectrum(alpha,d,2), spectrum(tau,d,3), spectrum(a,d,3)
    for t in (F(0), F(1,8)):
        gap = add_signed((1,entropy(shift(ra,t))), (1,entropy(shift(rb,t))),
                         (-1,entropy(shift(rab,t))))
        cost = F(0)
        for am,bm in [(x,r),(z,q)]:
            tab = [[(1-t)*F(trace(mul(a,kron(u,b))),6*d)+t/6 for b in bm] for u in am]
            rows = list(map(sum,tab))
            cols = list(map(sum,zip(*tab,strict=True)))
            require(min(tab[0]+tab[1]) >= 0 and sum(rows) == 1, "table")
            mu = rows[0]-rows[1]
            us = [(h-j)/(h+j) for h,j in zip(*tab,strict=True)]
            print("noise", t, "mass", *cols, "means", *us, "marginal", mu, flush=True)
            require(mu == (1-t)/5 and len(set(us)) == 3, "conditional means")
            var = sum(p*(y-mu)**2 for p,y in zip(cols,us,strict=True))
            cost += mu**2*var/4000
            gap = add_signed((1,gap),(-1,exact(rows)),(-1,exact(cols)),(1,exact(tab[0]+tab[1])))
        require(gap[0] > cost > 0, "strict gap")
        lo,hi = gap[0]/LOG[1],gap[1]/LOG[0]
        print("rank", 6 if t else 3, "cost in nats", cost,
              "gap in 10^-10 bits", (lo*10**10)//1, -((-hi*10**10)//1),flush=True)


def control():
    # A separate four-dimensional system can read both orthogonal records
    # perfectly. With Fourier entries i^(j*k)/2 these unnormalized records
    # are e0+e2 and e1-e3. The latter equals (f1-f3)/i.
    p, q = (1, 0, 1, 0), (0, 1, 0, -1)
    phases = ((1,0), (0,1), (-1,0), (0,-1))
    # These exact small Gaussian integers involve no transcendental functions.
    basis = [[phases[(i*j) % 4] for i in range(4)] for j in range(4)]

    def inner(u,v):
        # v may be a real vector. Return integer real and imaginary parts.
        a = [(x,0) if isinstance(x,int) else x for x in u]
        b = [(x,0) if isinstance(x,int) else x for x in v]
        t = list(zip(a,b,strict=True))
        return (sum(r*x+s*y for (r,s),(x,y) in t),
                sum(r*y-s*x for (r,s),(x,y) in t))

    require(all(inner(u, v) == (4*int(i == j),0)
                for i, u in enumerate(basis) for j, v in enumerate(basis)), "Fourier basis")
    require(all(a*a+b*b == 1 for u in basis for a,b in u), "squared overlaps")
    require(inner(p,p) == inner(q,q) == (2,0) and inner(p,q) == ZERO, "records")
    require(all(x*y == 0 for x, y in zip(p, q, strict=True)), "standard supports")
    require(all(inner(u,p) == ZERO or inner(u,q) == ZERO for u in basis), "Fourier supports")
    # Both qubit states have eigenvalues 3/10 and 7/10. A direct sum
    # with weights 1/2 gives the four positive eigenvalues and four zeros.
    law = [F(3,20), F(7,20)]*2+[F(0)]*4
    require(sum(law) == 1 and min(law) == 0, "direct sum")

    def g2(s):
        a = sum(s**j / (2*j*(2*j-1)) for j in range(1, 25))
        return a, a + s**25 / (1-s)

    lo, hi = add_signed((2, g2(F(1, 25))), (-1, g2(F(2, 25))))
    require(hi < 0 and lo > -F(1, 1000), "four-dimensional control")
    print("2 x 4 control, gap in 10^-10 bits", (lo*10**10)//LOG[0], -((-hi*10**10)//LOG[1]))


if __name__ == "__main__":
    example()
    control()
