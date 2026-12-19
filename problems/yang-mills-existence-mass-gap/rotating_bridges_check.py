"""Rational checks for the three-slab criterion. Python 3 standard library.

The projection and Hankel controls use finite Ising cycles. The last
calculation is a numerical test of rare antipodal bridges. None is a
claim about the calibrated four-dimensional gauge trajectory.
"""
from fractions import Fraction as F
from itertools import product
from math import exp, log, lgamma, expm1
from random import Random


def variance(w, f):
    z = sum(w)
    return sum(p*x*x for p, x in zip(w, f))/z - (sum(
        p*x for p, x in zip(w, f))/z)**2


def bernoulli_projection(w, f, site):
    out = []
    for i in range(4):
        j = i ^ (1 << site)
        out.append((w[i]*f[i]+w[j]*f[j])/(w[i]+w[j]))
    return out


def loss(w, f, site):
    p = bernoulli_projection(w, f, site)
    return sum(z*(x-y)**2 for z, x, y in zip(w, f, p))/sum(w)


def angles():
    rng = Random(5549001)
    count = 0
    # Exact binary maximal correlation squared is the squared determinant
    # divided by the product of all four marginal weights.
    for u, v, r in product((-1, 1), (-1, 1), (F(1,5), F(1,3), F(1,2))):
        w = [(1+r*u*x)*(1+r*x*y)*(1+r*y*v)
             for x, y in product((-1,1), repeat=2)]
        a, b, d, e = w
        c2 = (a*e-b*d)**2 / ((a+b)*(a+d)*(b+e)*(d+e))
        assert 0 < c2 < F(1,4)
        for _ in range(96):
            f = [F(rng.randint(-15,15),16) for _ in w]
            for i in (0,1):
                j = 1-i
                p = bernoulli_projection(w, f, j)
                q = bernoulli_projection(w, p, i)
                assert variance(w,q) == c2*variance(w,p)
                assert loss(w,q,j) == c2*loss(w,p,i)
                A = loss(w,p,i)
                B = loss(w,f,i)
                C = loss(w,f,j)
                if A > B+c2*C:
                    assert (A-B-c2*C)**2 <= 4*c2*B*C
                count += 1
    return count


def plus(first, second, a=1, b=1):
    return {i:a*first.get(i,0)+b*second.get(i,0) for i in first.keys() | second.keys()
            if a*first.get(i,0)+b*second.get(i,0)}


def scales(first, a):
    return {i:a*x for i,x in first.items()}


def parity(f, active, parity_index, c):
    # Term i represents spin_i * spin_k. The partner k is frozen.
    # The coefficient is r/(1+r^2) for zero-field transition r.
    out = {}
    for i, a in f.items():
        if i in active and i % 2 == parity_index:
            for j in (i-1, i+1):
                out[j] = out.get(j,0)+c*a
        else:
            out[i] = out.get(i,0)+a
    return out


def sweeps():
    counts = reproduced = 0
    for r, k in product((F(1,4), F(1,3), F(1,2)), (6, 8, 12, 16, 24, 32)):
        c = r/(1+r*r)
        active = set(range(1-k, k))
        n = 6*k
        def K(f):
            for p in (1,0,1):
                f = parity(f, active, p, c)
            return f

        def dot(f,g):
            # Equal-time spin partner cancels in each product.
            return sum(x*y*(r**abs(i-j)+r**(n-abs(i-j)))/(1+r**n)
                       for i,x in f.items() for j,y in g.items())

        def displacement(f):
            # Interval moves right. Return the derivative divided by log r.
            return sum(x*(r**(n-k+i)-r**(k-i))/(1+r**n)
                       for i,x in f.items() if i in active)

        start = {0:F(1)}
        m = (k-4)//2
        chain = [start]
        for _ in range(2*m+1):
            chain.append(K(chain[-1]))
        s = [dot(start, f) for f in chain]
        for a,b in product(range(m+1),repeat=2):
            assert dot(chain[a],chain[b]) == s[a+b]
            counts += 1
        assert all(s[l] >= s[l+1] for l in range(2*m+1))
        assert all(displacement(f) == displacement(start) for f in chain[:m+1])

        def Y(f):
            return plus(K(f), f, 1/(2*c*c), -1)
        t0, t1 = start, Y(start)
        for l in range(1,m+1):
            denom = (r**(2*l)+r**(-2*l))/2
            filtered = scales(t1,1/denom)
            assert displacement(filtered) == displacement(start)
            weighted = dot(filtered,filtered)-dot(filtered,K(filtered))
            assert 0 <= weighted <= (1-s[1])/denom**2
            t0,t1 = t1,plus(Y(t1),t0,2,-1)
            reproduced += 1
    return counts, reproduced


def rare():
    # Bound excess walk counts at antipodes before period replication.
    count = 0
    for t in (F(1,3), F(3,2), F(3)):
        previous = None
        for l in (16, 64, 512, 4096, 32768, 262144):
            r = l**(1/3)
            x = float(t*r)**2/l
            upper = expm1(x)+x*exp(x)
            if previous is not None:
                assert upper < previous
            previous = upper
            no_hub = (log(2.)-3*r*float(t)+l*log(float(t)*r)-lgamma(l+1))
            with_hub = log(2*l*r*float(t))-l*l
            assert with_hub-no_hub < -l
            assert 2*(2/3)**l < 0.01
            count += 1
    return count


if __name__ == "__main__":
    print("Conditional projection triples:", angles())
    pairs, derivatives = sweeps()
    print("Ising sweep Gram entries:", pairs)
    print("Exact filtered derivatives and weighted norms:", derivatives)
    print("Antipodal bridge bounds (numerical):", rare())
