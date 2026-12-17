#!/usr/bin/env python3
"""Exact finite controls for boundary-ranks.tex. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def simplex(n):
    return sorted((x for x in product(range(n), repeat=3) if sum(x) < n),
                  key=lambda x: (sum(x), x))


def counts():
    for n in range(1, 18):
        grid = simplex(n)
        size = len(grid)
        assert size == comb(n + 2, 3) == n * (n + 1) * (n + 2) // 6
        assert size == sum(comb(i + 2, 2) for i in range(n))
        for k in range(comb(n + 1, 3), size):
            assert (n - 1)**3 <= 6*k < (n + 2)**3
        assert sum(F(1, factorial(i)*factorial(n-1-i)) for i in range(n)) == \
            F(2**(n-1), factorial(n-1))
    print("Simplex dimensions and Lagrange factorials verified through degree 16")


def determinant(a):
    """Integer determinant by column pivoting by row swaps and fraction-free elimination."""
    n = len(a)
    x = [row[:] for row in a]
    prev, sign = 1, 1
    for k in range(n-1):
        i = next((i for i in range(k, n) if x[i][k]), None)
        if i is None:
            return 0
        if i != k:
            x[i], x[k] = x[k], x[i]
            sign *= -1
        for i in range(k+1, n):
            for j in range(k+1, n):
                q, r = divmod(x[k][k]*x[i][j]-x[i][k]*x[k][j], prev)
                assert r == 0
                x[i][j] = q
        prev = x[k][k]
    return sign*x[-1][-1]


def mult(z, w):
    a, b = z
    x, y = w
    return a*x-b*y, a*y+b*x


def zpow(q, n):
    a = (1, 0)
    for _ in range(n):
        a = mult(a, q)
    return a


def sample_test(n, parameter):
    """Evaluate z^alpha at a simplex of rational phases.

    The phases are ((m+i)/(m-i))^j. The sampling matrix is scaled
    by (m^2+1)^D with D=(n-1)^2. Its real Gram matrix after complex
    realification has determinant equal to the squared modulus of
    the determinant of the complex sampling matrix.
    """
    grid = simplex(n)
    m = parameter
    q = (m*m-1, 2*m)
    den = m*m+1
    D = (n-1)**2
    nodes = [zpow(q, j) for j in range(D+1)]
    def evaluate(u, v):
        d = sum(a*b for a, b in zip(u, v))
        return tuple(c*den**(D-d) for c in nodes[d])
    a = [[evaluate(u,v) for v in grid] for u in grid]
    x = [[z[0] for z in row]+[-z[1] for z in row] for row in a]
    x += [[z[1] for z in row]+[z[0] for z in row] for row in a]
    direct = determinant(x)
    # Multivariate Newton basis gives an independent triangular product.
    theory = F(den**(2*D*len(grid)))
    for u in grid:
        for k in u:
            for j in range(k):
                diff = [a-b*den**(k-j) for a,b in zip(nodes[k],nodes[j])]
                theory *= F(sum(v*v for v in diff), den**(2*k))
    assert direct == theory > 0
    x[-1] = x[0][:]
    assert determinant(x) == 0
    return len(grid)


def phases():
    n_tests = 0
    for n in range(2, 6):
        for m in (2, 3, 6):
            n_tests += sample_test(n, m)
    print("Complex Fourier determinant and rank-loss tests passed on",
          n_tests, "total simplex indices")


def markov():
    """Stationary path, two interior marks and both endpoints of each cube.

    Check the equality of a joint conditional expectation with its
    one-mark replacements, including a distant reflected partner.
    """
    states = range(3)
    tr = ((F(5,8),F(1,4),F(1,8)),
          (F(1,4),F(1,2),F(1,4)),
          (F(1,8),F(1,4),F(5,8)))
    assert all(sum(row) == 1 for row in tr)
    def power(n):
        x = [[int(i==j) for j in states] for i in states]
        for _ in range(n):
            x = [[sum(x[i][k]*tr[k][j] for k in states)
                  for j in states] for i in states]
        return x
    p2, p4 = power(2), power(4)
    f, g = (2,-1,-1), (0,3,-2)
    def predict(r, s, q):
        return sum(tr[r][i]*q[i]*tr[i][s] for i in states)/p2[r][s]
    h = {}
    for a, b in product(states, repeat=2):
        direct = sum(tr[a][i]*f[i]*p2[i][j]*g[j]*tr[j][b]
                     for i,j in product(states, repeat=2))
        via = sum(p2[a][k]*predict(a,k,f)*p2[k][b]*predict(k,b,g)
                  for k in states)
        assert direct == via
        h[a,b] = direct / p4[a][b]
    pairs = list(product(states, repeat=2))
    mean = sum(p4[a][b]*h[a,b]/3 for a,b in pairs)
    for gap in range(1, 9):
        p = power(gap)
        remote = sum(p4[a][b]*p[b][c]*p4[c][d]*h[b,a]*h[c,d]/3
                     for (a,b),(c,d) in product(pairs, repeat=2))
        q = power(gap+2)
        bare = sum(g[i]*p2[i][j]*f[j]*q[j][k]*f[k]*p2[k][l]*g[l]/3
                   for i,j,k,l in product(states, repeat=4))
        assert remote == bare and bare > mean*mean
    print("Two-mark boundary replacement and eight reflected products exact")


def projected_signs():
    """A reducing Gram component need not be visible entry by entry.

    Enumerate the binary output law independently on each side after
    conditioning on one latent column. Check every possible retained
    dimension for an explicit family of low-rank approximants.
    """
    sizes = range(2, 9)
    for n in sizes:
        sides = range(n)
        signs = (-1,1)
        d = n+2
        # Equally likely columns, symmetrized by a common fair sign.
        # The last columns have alternating signs, allowing cancellation.
        physical = [[F(1+int(i==j),3) for j in sides] for i in sides]
        extra = [[F((-1)**i), F((i%3)-1,2)] for i in sides]
        y = [a+b for a,b in zip(physical,extra)]
        def gram(z):
            return [[sum(a*b for a,b in zip(z[i],z[j]))/d
                     for j in sides] for i in sides]
        p, r, g = gram(physical), gram(extra), gram(y)
        assert all(g[i][j]==p[i][j]+r[i][j] for i,j in product(sides,repeat=2))
        assert g[0][1]<p[0][1] and r[1][0]<0
        # P = (I + (n+2) 11^T)/(9d) and R is independently estimated
        # here via the law. Its off-diagonal entries may be negative.
        law = {}
        def prob(i,u,l,z):
            return (1+u*z*y[i][l])/(2*n)
        for i,j,u,v in product(sides,sides,signs,signs):
            law[i,u,j,v] = sum(prob(i,u,l,z)*prob(j,v,l,z)
                               for l,z in product(range(d),signs))/(2*d)
        assert min(law.values())>=0 and sum(law.values())==1
        assert all(sum(law[i,u,j,v] for j,v in product(sides,signs))==F(1,2*n)
                   for i,u in product(sides,signs))
        centered = {k:v-F(1,4*n*n) for k,v in law.items()}
        obs = [[n*n*sum(u*v*centered[i,u,j,v] for u,v in product(signs,signs))
                for j in sides] for i in sides]
        assert obs==g
        for i,j in product(sides,repeat=2):
            assert p[i][j]==F(int(i==j)+n+2,9*d)
            assert obs[i][j]-p[i][j]==sum(a*b for a,b in zip(extra[i],extra[j]))/d
        for k in sides:
            # Retain the first k coordinate rows, a sum of k products.
            dv = sum(abs(x) for (i,u,j,v),x in centered.items() if i>=k)
            assert dv*n*n==sum(abs(obs[i][j]) for i,j in product(range(k,n),sides))
            assert dv*n*n>=obs[k][k]>=F(1,9*d)
    print("Projected Gram lower bound and exact binary laws for sizes 2 through 8")


if __name__ == "__main__":
    counts()
    phases()
    markov()
    projected_signs()
