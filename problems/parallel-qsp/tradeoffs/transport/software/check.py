"""Exact supplemental checks for real projections, weights and norm loss."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import projections as p


def check(flag):
    if not flag:
        raise ArithmeticError("unexpected value")


def reject(fn):
    try:
        fn()
    except ArithmeticError:
        return
    raise ArithmeticError("accepted bad input")


def evaluate(c, u):
    return sum(a*u**i*(1-u)**(len(c)-1-i) for i,a in enumerate(c))


def projected_products():
    roots = [(Q(-1), Q(0)), (Q(1,3), Q(3,7)), (Q(12,5), Q(2)), (Q(-1,5), Q(1,2))]
    count = 0
    for indices in product(range(4), repeat=3):
        sites = [roots[i] for i in indices]
        re, im, absolute, d = p.root_product(sites, (1,2,3))
        for exponent in (1, 2, 5):
            A, B = p.projections(re, im, absolute, exponent)
            for u in (Q(0), Q(1,3), Q(1,2), Q(1)):
                x = 2*u-1
                a,b = Q(1),Q(0)
                for _ in range(exponent):
                    for s,r in sites:
                        a,b = a*(x-s)+b*r,b*(x-s)-a*r
                check(evaluate(A,u) == (a+b)*d**exponent)
                check(evaluate(B,u) == (a-b)*d**exponent)
                count += 1
    return count


def inner(f, g):
    # Uniform probability measure on [-1,1].
    return sum(Q(x*y, i+j+1) for i,x in enumerate(f)
               for j,y in enumerate(g) if (i+j)%2 == 0)


def derivative(f):
    return [i*x for i,x in enumerate(f) if i]


def legendre(n):
    # Rodrigues formula in the monomial basis.
    out = [Q(0)]*(n+1)
    for j in range(n+1):
        if 2*j >= n:
            out[2*j-n] = Q((-1)**(n-j)*comb(n,j)*comb(2*j,n), 2**n)
    return out


def basis_checks():
    count = 0
    for j in range(21):
        f = legendre(j)
        leading = Q(comb(2*j,j),2**j)
        check(sum(f) == 1 and f[-1] == leading)
        for k in range(j+1):
            g = legendre(k)
            check(inner(f,g) == Q(int(j == k), 2*j+1))
            count += 1
            if j*k:
                a, b = derivative(f), derivative(g)
                v = inner(a,b) - inner([0]+a,[0]+b)
                check(v == Q(j*(j+1)*int(j == k),2*j+1))
                if j == k:
                    check(2*v/(j*leading)**2 ==
                          Q(2*j*(j+1), (2*j+1)*j*j)/leading**2)
                count += 1
    return count


def phase_checks():
    # Cauchy weights for roots i/2 and 2i. At phase -1, real roots +/-1.
    for t in (Q(-1), Q(1)):
        weights = [y/(t*t+y*y) for y in (Q(1,2),Q(2))]
        check([z/sum(weights) for z in weights] == [Q(1,2)]*2)
    # Four-site obstruction to lifting a block law to a label matching.
    # The inner modulus r is the positive root of r^2+5r/2-1 = 0.
    # Each inner column assigns more than one quarter to a given i/2 label.
    for t in (Q(1,3),Q(2,5)):
        check((t*t+Q(5,2)*t-1)*(t-Q(3,8)) > 0)
    # Quantitative margins for the high-moment example.
    lower = Q(33,100)/(Q(105,100)**2+Q(1,100)**2)
    upper = Q(34,100)/Q(95,100)**2
    check(lower > Q(299,1000) and upper < Q(377,1000))
    plus = 1/(Q(105,100)**2+Q(1,100)**2)
    minus = 1/Q(295,100)**2
    one = plus/(plus+upper)
    two = minus/(minus+lower)
    check(one>Q(70,100) and two<Q(28,100) and (one-two)/2>Q(1,5))
    check(Q(2,3)*(Q(34,100)+Q(105,100)/Q(95,100))<1)
    for n in range(20,4100,2):
        q=n//2
        check(6*Q(1,n-1)+Q(6,n) <= Q(13,n))
        check(6*Q(1,q-1)+Q(6,n) <= Q(20,n))
        check(12*n <= 13*(1<<(n-2)) and 12*n <= 20*(1<<(q-2)))
    check(Q(195,100)**2*Q(96,100)>3)


def small_controls():
    report = p.solve(p.parse(p.CASES/"band.json"),8)
    check(report == p.parse(p.CASES/"band-report.json"))
    check(report["unordered_splits"] == 35)
    for kind in report["methods"].values():
        check(kind["best_upper_bound_group"] == [1,4,5,8] and
              kind["unique_minimum_proved"])
    checks = [
        lambda: p.unique([("k",2),("k",2)]),
        lambda: p.labels(dict(k=2,q=True,sites=[[0,2]])),
        lambda: p.labels(dict(k=2,q=1,sites=[[0,1]])),
        lambda: p.labels(dict(k=2,q=1,sites=[[0.1,2]])),
        lambda: p.labels(dict(k=2,q=1,sites=[[0,False]])),
        lambda: p.projections([1],[0],[1],0),
        lambda: p.projections([1],[1],[3],1),
        lambda: p.norm_bounds([0,0],1),
    ]
    for case in checks:
        reject(case)
    return len(checks)


if __name__ == "__main__":
    print("Paired projection evaluations", projected_products())
    print("Legendre and weighted derivative pairings", basis_checks())
    phase_checks()
    print("Phase inequalities and 2040 even degree checks passed")
    print("Band report verified and invalid inputs rejected", small_controls())
