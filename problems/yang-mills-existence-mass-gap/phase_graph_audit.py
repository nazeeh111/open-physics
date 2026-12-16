"""Controls on graph Cauchy and discrete translation aliases."""
from fractions import Fraction as Q
from itertools import product
from math import asinh, sinh, sqrt, pi


def graph():
    n = 0
    for i,j,k in product(range(-4,5), repeat=3):
        # Three sectors of unequal weight. Multiplication models D,W
        # allow large state-dependent norms and exact graph Cauchy.
        probs = [Q(1,6), Q(1,3), Q(1,2)]
        d = [i*i,2-j,1+k]
        w = [2*i,k*j,1-i]
        mean = sum(a*c for a,c in zip(probs,w))
        z = [c-mean for c in w]
        def m(u):
            return sum(a*b for a,b in zip(probs,u))
        assert m([a*a*b*b for a,b in zip(d,z)])**2 <= (
            m([a**4*b*b for a,b in zip(d,z)])*m([x*x for x in z]))
        assert m([a**4*b*b for a,b in zip(d,w)])**2 <= (
            m([a**8 for a in d])*m([b**4 for b in w]))
        n += 1
    return n


def aliases():
    n = 0
    for mass, k, period in product((1,2,3),range(1,9), (1,2,4)):
        p = 2*pi*k/period
        r = asinh(p/mass)
        assert abs(mass*sinh(r)-p) < 1e-10
        assert mass*sinh(r-.01)<p<mass*sinh(r+.01)
        n += 1
    # On a translation representation with no boosts, p=2π fixes
    # every integer translate at positive energy. Continuous uniqueness
    # alone therefore does not justify the discrete mean.
    return n


if __name__ == "__main__":
    print("Graph Cauchy", graph(), "alias crossings", aliases())

def lognormal():
    from statistics import NormalDist
    from math import exp, sin
    normal = NormalDist()
    prev = [1.0]
    count = 0
    for n in range(1, 11):
        size = 1 << n
        # Means of exp(X-1/2) are differences of the translated normal CDF.
        cdf = [0.] + [normal.cdf(normal.inv_cdf(j / size) - 1)
                      for j in range(1, size)] + [1.]
        cur = [size*(b-a) for a,b in zip(cdf,cdf[1:])]
        for v,a,b in zip(prev,cur[::2],cur[1::2]):
            assert abs(v-(a+b)/2) < 2e-13
            count += 1
        for p in range(2,10):
            assert (sum(x**p for x in prev)/len(prev)
                    <= sum(x**p for x in cur)/len(cur)
                    <= exp(p*(p-1)/2))
            count += 1
        prev = cur
    # Normalized Fourier moments vanish at integer indices only.
    for j in range(101):
        assert abs(sin(2*pi*j)) < 1e-12
        assert abs(sin(2*pi*(j+.25))-1) < 1e-12
        count += 1
    return count


if __name__ == "__main__":
    print("Dyadic and Fourier controls",lognormal())
