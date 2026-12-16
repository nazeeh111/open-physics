#!/usr/bin/env python3
"""Exact checks for zero-flux.tex. No numerical spectrum is used."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product


def combine(*terms):
    c = Counter()
    for a, u in terms:
        c.update({x: a*v for x,v in u.items()})
    return Counter({x: v for x, v in c.items() if v})


def shift(x, axis, d=1):
    y = list(x)
    y[axis] += d
    return tuple(y)


def boundary(chain):
    c = Counter()
    for (x, dirs), u in chain.items():
        for j, axis in enumerate(dirs):
            rest = dirs[:j] + dirs[j+1:]
            c[(shift(x, axis), rest)] += (-1)**j*u
            c[(x, rest)] -= (-1)**j*u
    return combine((1,c))


def seam_geometry():
    cases = 0
    for t, x, y, _ in permutations(range(4)):
        base = (0, 0, 0, 0)
        for direction in (-1, 1):
            for q in (2, 3, 4, 5):
                for label in range(1,q):
                    def cell(k, *axes):
                        return Counter({(shift(base,t,k), axes): direction*label})

                    # The direct seam edge P replaces a three-edge detour H.
                    def P(k):
                        return cell(k,x)

                    def S(k):
                        return cell(k,y,x)

                    def H(k):
                        return combine((1,P(k)), (1,boundary(S(k))))

                    def V(k, chain):
                        return Counter({(a,axes+(t,)):v
                                        for (a,axes),v in chain(k).items()})

                    assert len(H(0)) == 3 and boundary(H(0)) == boundary(P(0))
                    old = combine((1,V(-1,H)), (1,V(0,H)))
                    left = combine((1,boundary(V(-1,H))), (1,H(0)))
                    right = combine((1,boundary(V(0,H))), (-1,H(0)))
                    assert combine((1,left),(1,right)) == boundary(old)
                    y1 = combine((1,V(-1,P)), (1,S(-1)))
                    y2 = combine((1,V(0,P)), (-1,S(1)))
                    assert boundary(y1) == combine((1,left),(-1,P(0)))
                    assert boundary(y2) == combine((1,right),(1,P(0)))
                    prism = combine((1,cell(-1,y,x,t)), (1,cell(0,y,x,t)))
                    assert boundary(prism) == combine((1,old),(-1,y1),(-1,y2))
                    assert boundary(boundary(prism)) == Counter()
                    assert all((a*direction*label) % q != 0 for a in (-1,1))
                    cases += 1
    return cases


def support(v):
    return sum(x != 0 for x in v)


def test_minimum(q, klein=False):
    # Oriented four-cycle with an extra diagonal.
    edges = [(0,1), (1,2), (2,3), (3,0), (0,2)]
    add = (lambda a,b: a ^ b) if klein else (lambda a,b: (a+b) % q)
    neg = (lambda a: a) if klein else (lambda a: (-a) % q)

    def bd(p):
        out = [0]*4
        for v,(i,j) in zip(p,edges):
            out[i] = add(out[i],neg(v))
            out[j] = add(out[j],v)
        return tuple(out)
    best = {}
    for p in product(range(q),repeat=5):
        key = bd(p)
        best[key] = min(best.get(key, 99), support(p))

    tested = nonbinary = 0
    for p in product(range(q),repeat=5):
        if support(p) != best[bd(p)]:
            continue
        for cycle in ((1,1,1,1,0), (1,1,0,0,-1), (0,0,1,1,1)):
            available = [j for j in range(5) if cycle[j] and p[j]]
            for mask in range(1, 1<<len(available)):
                H = [k for j,k in enumerate(available) if mask >> j & 1]
                Qlen = support(cycle)-len(H)
                traversed = [p[k] if cycle[k] > 0 else neg(p[k]) for k in H]
                a,count = Counter(traversed).most_common(1)[0]
                assert count*(q-1) >= len(H)
                u = tuple(add(x,neg(a) if d == 1 else a if d == -1 else 0)
                          for x,d in zip(p,cycle))
                assert bd(u) == bd(p)
                assert support(p) <= support(u) <= support(p)-count+Qlen
                assert len(H) <= (q-1)*Qlen
                nonbinary += len(H) > Qlen
                tested += 1
    return tested, nonbinary


# Integers in the ring Z[omega], omega^2 = -1 - omega.
one = (1,0)
zero = (0,0)
roots = [(1,0),(0,1),(-1,-1)]


def plus(x,y):
    return x[0]+y[0], x[1]+y[1]


def times(x,y):
    a,b = x
    c,d = y
    return a*c-b*d, a*d+b*c-b*d


def esum(S):
    x = zero
    for y in S:
        x = plus(x,y)
    return x


def character(e,v):
    return roots[sum(i*j for i,j in zip(e,v)) % 3]


def matrix_prod(a,b):
    return [[esum(times(a[i][k],b[k][j]) for k in range(2))
             for j in range(2)] for i in range(2)]


def test_fourier():
    # Independent orientation-sensitive model with three ternary periods.
    A = list(product(range(3), repeat=3))
    g = len(A)
    z = (0,0,0)
    U = defaultdict(list)
    U[0,0].append((z,5))
    U[1,1].append((z,7))
    for v, n in ((z,2), ((1,0,0),3), ((0,1,0),4), ((0,0,1),6)):
        U[0,1].append((v,n))
        U[1,0].append((tuple(-x % 3 for x in v),n))
    dims = (0,1)
    powers = defaultdict(dict)
    for e in A:
        K = [[esum(times((w,0),character(e,tuple(-x for x in v)))
                   for v,w in U[i,j]) for j in dims] for i in dims]
        power = K
        for t in range(1,9):
            if t % 2 == 0:
                tr = plus(power[0][0],power[1][1])
                assert tr[1] == 0 and tr[0] >= 0
                powers[t][e] = tr[0]
            power = matrix_prod(power,K)
    cases = 0
    for t, d in powers.items():
        C = Counter()
        for start in dims:
            paths = Counter({(start,z):1})
            for _ in range(t):
                nxt = Counter()
                for (i,v),weight in paths.items():
                    for j in dims:
                        for u,m in U[i,j]:
                            w = tuple((a+b) % 3 for a,b in zip(u,v))
                            nxt[j,w] += m*weight
                paths = nxt
            for (i,v),a in paths.items():
                if i == start:
                    C[v] += a
        for T in A:
            assert esum(times((d[e],0),character(e,T)) for e in A) == (g*C[T],0)
            assert d[T] <= d[z]
            cases += 1
    for t in (2,4):
        a, b = powers[t], powers[2*t]
        assert sum(b.values()) <= sum(x*x for x in a.values()) <= a[z]*sum(a.values())
        assert sum(v for e,v in b.items() if e != z) <= (sum(a.values())-a[z])**2
    return cases


def test_scalars():
    # The constants used in the three spatial estimates and the time step.
    h = Q(27,50)
    assert Q(510,949) < h and (4*h)**3/128 < Q(79,1000)
    assert 2*h**2*(4*h)**6 < 60 and 60*Q(1,64) == Q(15,16)
    assert Q(1,50) - Q(202,10000)/10 - Q(1,600) > 0
    cases = 0
    for a in range(0,13):
        for b in range(a+1):
            for c in range(b+1):
                v = (500-a-b-c, a, b, c)
                p = [Q(x,500) for x in v]
                P = sum(x**2 for x in p)
                if 1/P-1 > Q(1,10):
                    continue
                d = 1-P
                lower = d + d*d/2
                assert (1-p[0])/p[0] <= h*lower
                p4 = sum(x**4 for x in p)
                y = 1-p4
                upper = sum(y**k/k for k in range(1,5)) + y**5/(5*(1-y))
                assert upper <= 4*h*lower
                assert P*P/p4-1 <= 2*h*h*lower*lower
                cases += 1
    return cases


def test_recovery():
    cases = 0
    for g in (1,2,8,27,64):
        for tiny in (1, 10**3, 10**5, 10**7):
            for m in (1,3,11):
                v = [tiny+i % 4 for i in range(g)] + list(range(1,m+1))
                p = [Q(x,sum(v)) for x in v]
                V = sum(x*(x-Q(1,g))**2 for x in p)
                assert V == sum(x**3 for x in p) - 2*sum(x**2 for x in p)/g + Q(1,g*g)
                assert sum(x for x in p if x < Q(1,2*g)) <= 4*g*g*V
                if tiny >= 10**5:
                    assert sum(x >= Q(1,2*g) for x in p) == g
                cases += 1
    return cases


if __name__ == "__main__":
    print("Oriented lifted fillings", seam_geometry())
    counts = [test_minimum(q) for q in (2,3,4,5)] + [test_minimum(4,klein=True)]
    assert counts[0][1] == 0 and counts[1][1] > 0
    print("Minimal seam comparisons and cases with |H|>|Q|", counts)
    print("Fourier entries", test_fourier())
    print("Power comparisons", test_scalars())
    print("Recovery checks", test_recovery())
    print("All exact finite checks passed.")
