"""Exact chart tests on all Conway–Kochen frames and integer bounds in the proof.

Keep a rational diagonal metric in the non-unit frames. Rescaling each
coordinate and slope by a nonzero constant leaves every degree unchanged.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run with assertions.")


def cap(s):
    """Ceiling of (1-1/sqrt(2))*s, for nonnegative integral s."""
    return s - isqrt(s*s//2)


def numerical():
    budgets = 0
    for n in range(3, 32):
        for h in range(7, n-2):
            m = n-3-h
            for r in range(h//2 + 1):
                f = (2*(2*h-3*r)+2)//3
                bonus = int(h == 7 and r == 3)
                assert f + cap(max(0, m-f+bonus)) >= m-r-8
                budgets += 1
        if n < 9:
            continue
        m = n-9
        # h = 6. Cases (r, f, reciprocal variables, cost of
        # removing the chosen double-weight vertex and its neighbours).
        for r, f, q, removal in [(1,8,0,0), (3,4,0,4), (3,5,0,5), (3,6,1,5),
                                 (3,6,0,0), (3,7,1,0), (3,8,2,0)]:
            weight = 2*bool(removal) + cap(max(0,m-f-removal))
            assert f-q+weight >= m-r-8
            budgets += 1

    # Each degree-three basis has a leaf. A contribution below three
    # needs one extra half-unit from a neighbouring degree-two basis.
    counts = 0
    best = 0
    for ell, a, b, c in product(range(11), range(13), range(16), range(8)):
        twice = 6*ell+5*a+4*b+3*c
        if a<c or twice>62 or twice%2:
            continue
        upper = twice + min(c//2,b)
        assert upper*15553 < 10**6
        best = max(best,upper)
        counts += 1
    print("Verified",budgets,"chart estimates and",counts,"degree counts. Largest angular multiplier",best)


class Poly(dict):
    """Monomials are sorted tuples of variable indices, coefficients rational."""
    def __add__(self, other):
        out = Poly(self)
        for key,value in other.items():
            out[key] = out.get(key,0)+value
            if not out[key]:
                del out[key]
        return out

    def __mul__(self, other):
        if not isinstance(other,Poly):
            return Poly({k:x*other for k,x in self.items() if x*other})
        out = Poly()
        for m,a in self.items():
            for n,b in other.items():
                out = out + Poly({tuple(sorted(m+n)):a*b})
        return out

    def at(self, values):
        assert all(len(m)<=2 for m in self)
        return sum(c*prod(values[j] for j in m) for m,c in self.items())


one,zero = Poly({():Q(1)}),Poly()


def independent(pool, horizontal, edges):
    @lru_cache(None)
    def best(vertices):
        if not vertices:
            return 0,()
        v = max(sorted(vertices),key=lambda y:len(edges[y]&vertices))
        rem = vertices-{v}
        a,L = best(rem-edges[v])
        return max((a+1+int(v in horizontal),L+(v,)),best(rem))
    weight,selected = best(frozenset(pool))
    assert weight>=cap(len(pool)+len(pool&horizontal))
    return weight,set(selected)


def chart(coords, edges, frame, i, double, tally):
    n = len(coords)
    axes = [coords[x] for x in frame]
    metric = [sum(t*t for t in row) for row in axes]
    D = range(3)
    X = [[Q(sum(a*b for a,b in zip(v,axes[k])),metric[k]) for k in D] for v in coords]
    plane = set().union(*(edges[x] for x in frame))-set(frame)
    inside = set(range(n))-plane-set(frame)
    assert all(all(X[v]) and edges[v]&inside for v in inside)
    assert len(plane)==sum(len(edges[x])-2 for x in frame)
    values = []
    def new(x):
        values.append(x)
        return Poly({(len(values)-1,):Q(1)})
    rays = [[zero]*3 for _ in coords]
    for j,x in enumerate(frame):
        rays[x][j] = one
    chosen,done = set(),set()
    r = q = 0
    for y in sorted(plane):
        if y in done:
            continue
        group = {y}|(edges[y]&plane)
        assert len(group)<=2
        done.update(group)
        v = max(sorted(group),key=lambda z:len(edges[z]&inside))
        j,k = sorted(d for d in D if X[v][d])
        if k==i:
            j,k = k,j
        t = new(X[v][j]/X[v][k])
        rays[v][j],rays[v][k] = t,one
        if j==i:
            chosen.add(v)
        if len(group)==2:
            r += 1
            mate, = group-{v}
            if j==i and double:
                q += 1
                chosen.add(mate)
                rays[mate][j],rays[mate][k] = new(X[mate][j]/X[mate][k]),one
            else:
                rays[mate][j],rays[mate][k] = one,t*Q(-metric[j],metric[k])

    W = {v for v in inside if not edges[v]&chosen}
    H = {v for v in inside if any(not X[y][i] for y in edges[v]&plane)}
    w,S = independent(W,H,edges)
    assert w==len(S)+len(S&H) and not any(edges[v]&S for v in S)
    f = 0
    for v in sorted(inside-S):
        rays[v][i] = one
        for u in edges[v]&chosen:
            d, = (j for j in D if j!=i and X[u][j])
            assert rays[u][d]==one and not rays[v][d]
            rays[v][d] = rays[u][i]*Q(-metric[i],metric[d])
            f += 1
        for j in D:
            if not rays[v][j]:
                rays[v][j] = new(X[v][j]/X[v][i])
    assert f==sum(len(edges[u]&inside) for u in chosen)

    for v in sorted(S):
        j,k = (d for d in D if d!=i)
        if v in H:
            u, = (y for y in edges[v]&plane if not X[y][i])
            if rays[u][j]==one:
                j,k = k,j
            assert rays[u][k]==one
            rays[v][k] = rays[u][j]*Q(-metric[j],metric[k])
        else:
            rays[v][k] = new(X[v][k]/X[v][j])
        rays[v][j] = one
        y = min(edges[v]&inside)
        assert rays[y][i]==one
        rays[v][i] = (rays[y][j]*(-metric[j])+rays[y][k]*rays[v][k]*(-metric[k]))*Q(1,metric[i])
        assert all(rays[u][i] in (zero,one) for u in edges[v])

    assert len(values)==n-3-r+len(inside)-f+q-w
    for v in range(n):
        actual = [p.at(values) for p in rays[v]]
        assert any(actual)
        for j,k in combinations(D,2):
            assert actual[j]*X[v][k]==actual[k]*X[v][j]
        for z in edges[v]:
            if v>=z:
                continue
            residual = sum((rays[v][j]*rays[z][j]*metric[j] for j in D),zero)
            assert residual.at(values)==0
            tally["equations"] += 1
    tally["charts"] += 1
    tally["double slopes"] += q
    tally["horizontal savings"] += len(S&H)
    return len(values)


def controls():
    coords = json.loads(Path("cert/upper.json").read_text())["rays"]
    n = len(coords)
    G = [{u for u,p in enumerate(coords) if sum(a*b for a,b in zip(p,v))==0} for v in coords]
    frames = [t for t in combinations(range(n),3) if all(a in G[b] for a,b in combinations(t,2))]
    assert n==31 and len(frames)==17
    tally = Counter()
    sizes = [chart(coords,G,t,i,d,tally) for t in frames for i in range(3) for d in (False,True)]
    assert tally["double slopes"] and tally["horizontal savings"] and min(sizes)<=n+5
    print("Conway–Kochen",len(frames),"frames",dict(tally))
    print("Variables across the tested charts",min(sizes),"through",max(sizes))


if __name__=="__main__":
    numerical()
    controls()
