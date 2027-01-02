#!/usr/bin/env python3
"""Exact finite checks for the sampled comparison. No proof of the analytic limits."""
from fractions import Fraction as Q
from random import Random

def require(statement, detail):
    if not statement:
        raise ArithmeticError(detail)

def common_term_example():
    cases = 0
    for m in range(2, 33):
        n = 2 ** (200 * m)
        l = n - 2 * m + 1
        r, a = Q(4*m, l), Q(m-1, 2*l)
        # The smooth discrepancy is one unit removed at 0 and added at 1.
        for G in (2, 3, 17, 2**(m*m)):
            p, x = (m, m-1, l), (m-1, m, l)
            require(sum(p) == sum(x) == n, ('degree', m))
            require(all(xi <= G*pi for xi,pi in zip(x,p)), ('sublist',m,G))
            require(tuple(xi-pi for xi,pi in zip(x,p)) == (-1,1,0), ('cost',m))
            cases += 1
        require(2*a <= Q(1,2) and r <= Q(1,2), ('log range',m))
        require(2*m*a+4*l*a <= 4*m, ('real lower',m))
        require(r*(m-1)+2*r*l <= 9*m, ('disk upper',m))
        require(r/a <= 16, ('ratio',m))
        # e < 4 proves the strict separation used to lower bound h(0).
        require(r*16**(m-1)*4**(13*m) < 1, ('height',m))
        # The excess beats (log N)/200 in every case, using only (r/2)/a >= 4.
        require(r/(2*a) >= 4 and 4**(m-1) >= 2**m, ('gap',m))
    print(cases, "sparse sublists with a certified common-log excess >= log(N)/200")

def prefix(u):
    mean = sum(u)/len(u)
    value = best = 0
    for ua in u:
        value += mean-ua
        best = max(best, value)
    require(value == 0, 'prefix endpoint')
    return best

def means(row):
    return sum(row)/len(row)

def cycle(F):
    b = len(F[0])
    maxima = [max(row[a]-row[(a+1) % b] for row in F) for a in range(b)]
    price = sum(maxima)
    require(price >= 0, 'cycle cost')
    c = [Q(0)]
    for M in maxima[:-1]:
        c.append(c[-1]-M)
    av = means(c)
    c = [t-av for t in c]
    for row in F:
        z = [t-means(row)-ci for t,ci in zip(row,c)]
        require(sum(z) == 0 and z == sorted(z) and z[-1]-z[0] <= price, 'simplex')
    return price, c

def aggregation():
    rng = Random(112239)
    probes = 9
    trials = group_cases = 0
    for lists in range(1,8):
        for b in range(2,9):
            widths = [b+rng.randrange(2) for _ in range(lists)]
            sizes = [m*rng.randint(5,7) for m in widths]
            p = [Q(n,sum(sizes)) for n in sizes]
            require(all(Q(1,2)<=pi*lists<=2 for pi in p), 'sizes')
            # Repeated positions, ties, one-signed and mixed test arrays.
            F = [[[Q(rng.randrange(-3,3), rng.randrange(1,4)) for _ in range(w)]
                  for _ in range(probes)] for w in widths]
            S = [[sum(row) for row in arr] for arr in F]
            total = [sum(s[j] for s in S) for j in range(probes)]
            d = [s[0]-p[i]*total[0] for i,s in enumerate(S)]
            residual = [[s[j]-p[i]*total[j]-d[i] for j in range(probes)]
                        for i,s in enumerate(S)]
            bound = max(abs(t) for row in residual for t in row)
            price, c = zip(*(cycle(arr) for arr in F))
            C = [[ci+d[i]/len(cs) for ci in cs] for i,cs in enumerate(c)]
            require(sum(map(sum,C))==0, 'constants')
            group_cases += lists
            for step in range(12):
                if step==0:
                    u = [[Q(1)]*w for w in widths]
                elif step==1:
                    u = [[Q(0)]*w for w in widths]
                elif step==2:
                    u = [[Q(int(i%2==0))]*w for i,w in enumerate(widths)]
                else:
                    u = [[Q(rng.randrange(-9,10),rng.randrange(1,5)) for _ in range(w)]
                         for w in widths]
                m = [means(ui) for ui in u]
                mean = sum(mi*pi for mi,pi in zip(m,p))
                median = sorted(m)[lists//2]
                rhs = sum(prefix(ui)*pr for ui,pr in zip(u,price))
                rhs += bound * sum(abs(mi-median) for mi in m)
                for j in range(probes):
                    lhs = sum(ua*(f-ca) for ui,arr,cs in zip(u,F,C)
                              for ua,f,ca in zip(ui,arr[j],cs))-mean*total[j]
                    require(lhs <= rhs, ('contrast',b,lists,step,j))
                    trials += 1
    print(group_cases, "rational cycle polytopes and", trials, "aggregate contrast inequalities")

if __name__ == "__main__":
    common_term_example()
    aggregation()
