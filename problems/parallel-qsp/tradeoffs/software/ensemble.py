"""Exact tests of the two-color determinant rule on distinct real sites.

The optional choose() routine derandomizes a supplied finite weighted sum
of squared evaluations on both bins. This tests the conditional expectation
step separately from any geometric estimate of the continuous norm.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm, prod

from check import insist


def determinant(a):
    """Fraction-free elimination for a positive semidefinite Gram matrix."""
    if not a:
        return 1
    prev, n = 1, len(a)
    for j in range(n-1):
        pivot = a[j][j]
        if not pivot:
            return 0
        insist(pivot > 0, "negative pivot")
        for r in range(j+1, n):
            for c in range(j+1, n):
                v, rem = divmod(pivot*a[r][c]-a[r][j]*a[j][c], prev)
                insist(rem == 0, "inexact elimination")
                a[r][c] = v
        prev = pivot
    return a[-1][-1]


def delta(s):
    return prod(abs(a-b) for a, b in combinations(s, 2))


def weights(sites):
    den = {a: prod(abs(a-b) for b in sites if a != b) for a in sites}
    top = lcm(*den.values())
    return {a: top//d for a, d in den.items()}


def fixed(n, w, have, omit):
    """Sum |V(S)|² product_{a in S} w(a) over restricted n-subsets."""
    free = {a: v*prod((a-b)**2 for b in have)
            for a, v in w.items() if a not in have and a not in omit}
    m = n-len(have)
    if m < 0 or m > len(free):
        return 0
    moment = [sum(v*a**j for a, v in free.items()) for j in range(2*m-1)]
    scale = delta(have)**2 * prod(w[b] for b in have)
    return scale*determinant([moment[j:j+m] for j in range(m)])


def tilted(w, z):
    x, y = z
    return {a: v*((a-x)**2+y*y) for a, v in w.items()}


def choose(sites, queries):
    """Use distinct integer sites and (integer real part, integer imaginary
    part, positive rational weight) queries on a common grid.

    Return complementary bins and the initial and final objectives. The
    objective is the weighted sum of the two squared monic moduli. Scaling
    the grid affects all prices by the same factor at fixed degree.
    """
    insist(sites and len(set(sites)) == len(sites) and len(sites)%2 == 0
           and all(type(a) is int for a in sites), "distinct even grid")
    insist(queries and all(type(x) is int and type(y) is int and
                           type(c) in (int, Q) and c > 0 for x, y, c in queries), "queries")
    n = len(sites)//2
    w = weights(sites)
    losses = [(tilted(w, (x, y)), c) for x, y, c in queries]

    def expected(s, t):
        mass = fixed(n, w, s, t)
        loss = sum(c*(fixed(n, a, s, t)+fixed(n, a, t, s)) for a, c in losses)
        return Q(loss, mass)
    left, right = (), ()
    start = current = expected(left, right)
    for a in sites:
        choices = []
        if len(left) < n:
            choices.append((left+(a,), right))
        if len(right) < n:
            choices.append((left, right+(a,)))
        value, left, right = min((expected(s, t), s, t) for s, t in choices)
        insist(value <= current, "conditional price increased")
        current = value
    return left, right, start, current


def main():
    count = 0
    for n in range(1, 5):
        z = (-11, -9, -3, -1, 2, 4, 7, 11)[:2*n]
        w = weights(z)
        choices = [(s, tuple(a for a in z if a not in s)) for s in combinations(z, n)]
        normal = [delta(s)**2*prod(w[a] for a in s) for s, _ in choices]
        scale = Q(normal[0], prod(map(delta, choices[0])))
        insist(all(v == scale*delta(s)*delta(t) for (s,t),v in zip(choices, normal)),
               "incorrect complement weights")
        probes = [(-13,0), (0,0), (0,3), (5,2), (7,0), (13,0)]
        for x, y in probes:
            values = {a: (x-a)**2+y*y for a in z}
            twisted = tilted(w, (x,y))
            for flags in product((0,1,2), repeat=min(4, 2*n)):
                s = tuple(a for a, b in zip(z, flags) if b == 1)
                t = tuple(a for a, b in zip(z, flags) if b == 2)
                if max(len(s), len(t)) > n:
                    continue
                tally = sum(v*prod(values[a] for a in u)
                            for (u, _),v in zip(choices, normal)
                            if set(s) <= set(u) and set(t).isdisjoint(u))
                insist(fixed(n, twisted, s, t) == tally, "conditional determinant")
                count += 1
            if y == 0 and x not in z:
                mean = Q(fixed(n, twisted, (), ()), sum(normal)*prod(abs(a-x) for a in z))
                insist(1 <= mean <= 1+Q(max(z)-min(z),2*min(abs(a-x) for a in z)),
                       "mean quotient")
        queries = [(x,y,i+1) for i,(x,y) in enumerate(probes)]
        s, t, start, end = choose(z, queries)
        price = sum(c*sum(prod((x-a)**2+y*y for a in g) for g in (s,t)) for x,y,c in queries)
        insist(price == end <= start, "finite sum decision")
    print("Conditional determinants", count, "four exact decreases or ties")


if __name__ == "__main__":
    main()
