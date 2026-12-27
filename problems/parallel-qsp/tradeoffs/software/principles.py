"""Exact finite checks for the transport and statistical rate arguments.

This file checks examples and identities. It is not the asymptotic proof.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from check import enclosure, evaluate, insist, multiply


def transport():
    roots = [None, -1, Q(-1,2), Q(-1,4), Q(1,4), Q(1,2), 1]
    def p(js):
        a = [1]
        for j in js:
            a = multiply(a, [-roots[j], 1])
        return a

    def lower(js):
        return max(abs(evaluate(p(js), t)) for t in (-1, 1, Q(-1,2), Q(1,2)))

    splits = []
    for u in combinations(range(2, 7), 2):
        row = [1, *u]
        rest = sorted(set(range(1, 7))-set(row))
        splits.append(lower(row)*lower(rest))
    insist(len(splits) == 10 and min(splits) == Q(135, 256), "cubic lower")
    bounds = {}
    for label, where, tree, exact in [
        (136, Q(1,2), "10100", Q(9,16)),
        (245, -1, "100", Q(15,16)),
        (155, 1, "11000", Q(1,2)),
        (226, -1, "10100", Q(1,2)),
        (344, -1, "0", Q(75,64)),
    ]:
        lo, hi = enclosure(p(map(int, str(label))), [where, tree])
        insist(lo == hi == exact, "cubic interval identity")
        bounds[label] = hi
    fractional = [136, 155, 226, 344]
    insist(sorted("".join(map(str, fractional))) == list("112233445566"), "tuple law")
    square = prod(bounds[j] for j in fractional)
    insist(square == Q(675,4096) < (bounds[136]*bounds[245])**2 == min(splits)**2,
           "strict integrality gap")


def high_precision():
    # M=2, k=4, z=2+i, omega=1. The directions Re(z^j) obey a
    # recurrence with real integer coefficients. The remaining .52
    # of the trace can be placed at four distinct fixed eigenvalues.
    z = [1,2]
    for j in range(2,13):
        z.append(4*z[-1]-5*z[-2])
    n, k, d = 12, 4, Q(12,25)
    y = [2*d*i/(n*(n+1)) for i in range(1,n+1)]
    fixed = [Q(j,100) for j in (7,10,15,20)]
    insist(len(set(y+fixed)) == n+4 and sum(y+fixed) == 1, "spectrum")
    direction = [0,0]+z[2:]
    e = Q(1,10**60)
    base = [sum(a**j for a in y) for j in range(n+1)]
    changed = [u+e*v for u,v in zip(base,direction)]
    polynomials = []
    for moments in (base, changed):
        coeffs = [Q(1)]
        for j in range(1,n+1):
            coeffs.append(-sum(coeffs[j-h]*moments[h] for h in range(1,j+1))/j)
        f = coeffs[::-1]
        step = d/(2*n*(n+1))
        for a in y:
            insist(a-step > 0 and evaluate(f,a-step)*evaluate(f,a+step) < 0,
                   "disjoint root bracket")
        # Independent power sums by traces of the companion matrix.
        cols = [[int(j == h) for j in range(n)] for h in range(n)]
        for j in range(1,n+1):
            cols = [[v-c*col[-1] for v,c in zip([0]+col[:-1], f)] for col in cols]
            insist(sum(col[i] for i,col in enumerate(cols)) == moments[j],
                   "moment recovery")
        polynomials.append(f)
    insist(polynomials[0] != polynomials[1], "moment direction is nontrivial")
    t4 = [1,0,-8,0,8]
    target = [0]*k + multiply(t4,t4)
    insist(sum(a*v for a,v in zip(target, direction, strict=True)) == 742233,
           "power direction")
    return fixed+y


def adaptive_law(spectrum):
    # Two interleaved cycles, acting on (0,2) and (1,3). The last choice
    # depends on the first cycle's sign. Check all tables without rounding.
    def test(a, sign):
        i,j,r,s = a
        v = [1+x if sign[0] == 1 else 1-x for x in spectrum]
        p = [[x*x for x in spectrum], [Q(1+i*x, 2) for x in spectrum],
             [Q(1-j*x*x,2) for x in spectrum], [t/2 for t in v]]
        for col,bit in zip(p,a):
            if bit == -1:
                col[:] = [1-x for x in col]
        joint = known = Q(1)
        for u,w,sg in [(0,2,sign[0]), (1,3,sign[1])]:
            first = [x*y for x,y in zip(spectrum,p[u])]
            second = [x*y for x,y in zip(spectrum,p[w])]
            joint *= (sum(first)*sum(second)+sg*sum(x*y for x,y in zip(first,second)))/2
            known *= sum(x*y*(int(sg==1) if i==j else Q(1,2))
                         for i,x in enumerate(first) for j,y in enumerate(second))
        insist(joint == known >= 0, "conditional law")
        return joint
    weights = [test(a[:4], a[4:]) for a in product([-1,1],repeat=6)]
    insist(len(weights)==64 and sum(weights)==1, "posterior normalization")


def signed_frequency():
    # Two tests chosen uniformly. A two-copy cycle on (1/2,1/2)
    # gives mean 1/2 for a constant, and T_2(1/2)^2/2 for the product.
    # We track the second coordinate, representing T_4 = 2 T_2^2 - 1.
    from poly import evaluate as value, T
    x = Q(1, 2)
    total = raw = Q(0)
    for coefficient, word in ((2, (2, 2)), (-1, (0, 0))):
        selection = Q(1, 2)*Q(abs(coefficient), 3)
        response = sum(y*y*value(T(word[0]), y)*value(T(word[1]), y)
                       for y in (x, x))
        total += selection*2*3*(1 if coefficient > 0 else -1)*response
        raw += selection*2*response
    insist(total == 2*x*x*value(T(4), x) == -Q(1, 4), "signed frequency")
    insist(raw == Q(1, 4), "negative control for missing weight")


def design():
    m,d = Q(4,5)**2, Q(4,5)**3
    def f(c):
        return c/(d*(1-d))+m*m*c*(1-c)/(d*(d-m*m)*(1-c+c*d))
    # The difference after multiplication by 1-c+c*d has degree <= 2.
    for c in (Q(0), Q(1,2), Q(1)):
        insist((Q(1265625,238144)-f(c))*(1-c+c*d) == 625*(c-Q(45,61))**2/64,
               "one-query quadratic")
    insist(16/f(Q(45,61)) == Q(3810304,1265625) > 3, "rate lower bound")


if __name__ == "__main__":
    transport()
    design()
    signed_frequency()
    adaptive_law(high_precision())
    print("Cubic gap, statistical base, 12 moments and 64 adaptive transcripts checked")
