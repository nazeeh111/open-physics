#!/usr/bin/env python3
"""Independent discriminating checks of the periodic Wilson packet.

These small finite graphs test identities and failure modes, not large-lattice
estimates. Run with python3 per_adversary.py and standard library.
"""
from itertools import product
from fractions import Fraction
from random import Random
from math import log


def check(test, what):
    if not test:
        raise ArithmeticError(what)


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def trace_word(ops):
    a = ops[0]
    for b in ops[1:]:
        a = mm(a,b)
    return sum(a[i][i] for i in range(len(a)))


def projections():
    signs = list(product((-1,1),repeat=2))
    # Single-site gauge transformation flips both parallel oriented links.
    # Spatial multiplier is 2 for aligned signs and 1 otherwise.
    def k(a,b):
        return 3**sum(x==y for x,y in zip(a,b))
    def m(a):
        return 2 if a[0]==a[1] else 1
    full = [[m(a)*m(b)*(k(a,b)+k(a,(-b[0],-b[1]))) for b in signs] for a in signs]
    plain = [[2*m(a)*m(b)*k(a,b) for b in signs] for a in signs]
    def moments(edges):
        z = trace_word(edges)
        def obs(t):
            return [[v*a[0]*a[1] for v in row] for row,a in zip(t,signs)]
        mu = Fraction(trace_word([obs(edges[0])]+edges[1:]),z)
        c = Fraction(trace_word([obs(t) for t in edges[:2]]+edges[2:]),z)-mu**2
        return mu,c
    cases = 0
    for r in range(2,26,2):
        all_projected = [full]*r
        cuts = [plain if i in (0,r//2) else full for i in range(r)]
        mu,c = moments(all_projected)
        check((moments(cuts)==(mu,c))==(r>=4),"at least one projector")
        noise = 2/(log(3)/2)+1/(log(3)/2)**2
        check(c*(1-mu**2+noise)>=(1-mu**2)**2,"cut Gaussian lower")
        cases += 1
    return cases


# Signed basis of quaternions. Positive 1,2,3,4 denote 1,i,j,k.
Q8 = (1,2,3,4,-1,-2,-3,-4)
def mul(a,b):
    p,q = abs(a),abs(b)
    if p==1:
        v=q
    elif q==1:
        v=p
    elif p==q:
        v=-1
    else:
        v=(9-p-q)*(1 if (q-p)%3==1 else -1)
    return v if a*b>0 else -v
def inv(a):
    return a if abs(a)==1 else -a
def weight(a):
    return 4 if a==1 else 1 if a==-1 else 2
def bond(a,b):
    return weight(mul(inv(a),b))
conv = {(a,b):sum(bond(a,u)*bond(u,b) for u in Q8) for a,b in product(Q8,repeat=2)}


def solve(n,relations):
    edges = [[] for i in range(n)]
    for i,j,p in relations:
        edges[i].append((j,p))
        edges[j].append((i,p))
    bits = [None]*n
    for i in range(n):
        if bits[i] is not None:
            continue
        bits[i] = 0
        stack = [i]
        while stack:
            a = stack.pop()
            for b,p in edges[a]:
                if bits[b] is None:
                    bits[b] = bits[a]^p
                    stack.append(b)
                elif bits[b] != bits[a]^p:
                    return None
    return bits


def gauge_swaps():
    check(mul(2,3)==4 and mul(3,2)==-4,"Q8 conventions")
    check(all(mul(mul(a,b),c)==mul(a,mul(b,c)) for a,b,c in product(Q8,repeat=3)),
          "Q8 associativity")
    rng = Random(324398)
    cases = badg = badc = 0
    for m in [5,8]:
        for _ in range(350):
            # 16 means an interior plaquette mark. All four columns retained.
            mask = [rng.choice([0,0,1,2,4,8,3,6,9,15,16,16]) for j in range(m)]
            relations = []
            for j in range(m):
                for e in range(4):
                    if mask[j]!=16 and not(mask[j]>>e&1):
                        continue
                    i=8*j+e
                    relations.extend([(i,8*((j+1)%m)+e,int(j==m-1)),
                                      (i,8*j+4+e,0),(i,8*j+4+(e+1)%4,0)])
            bits = solve(8*m,relations)
            if bits is None:
                continue
            knots = [[rng.choice(Q8) for u in range(8*m)] for c in range(2)]
            inside = [[rng.choice(Q8) for u in range(4*m)] for c in range(2)]
            def value(swap, change_gauge=True, cross=True):
                total = 1
                for j in range(m):
                    face = 1
                    for e in range(4):
                        i=8*j+e
                        k=8*((j+1)%m)+e
                        if mask[j]!=16 and not(mask[j]>>e&1):
                            continue
                        column = 1
                        for c in (0,1):
                            ci = c^(bits[i]*swap)
                            ck = c^(bits[k]*swap)^int(swap and cross and j==m-1)
                            def gauge(u):
                                v=8*j+4+u%4
                                return knots[c^(swap*change_gauge*bits[v])][v]
                            x = knots[ci][i]
                            y = mul(mul(gauge(e),knots[ck][k]),inv(gauge(e+1)))
                            if mask[j]==16:
                                z=inside[ci][4*j+e]
                                column *= bond(x,z)*bond(z,y)
                            else:
                                column *= conv[x,y]
                        total *= column if mask[j]==16 else column-1
                    if mask[j]==16:
                        for c in (0,1):
                            flux=1
                            for e in range(4):
                                ci = c^(swap*bits[8*j+e])
                                flux = mul(flux,inside[ci][4*j+e])
                            face *= weight(flux)
                        total *= face-1
                return total
            v = value(False)
            check(value(True)==v,"nonabelian projected change of closure")
            badg += value(True,change_gauge=False)!=v
            badc += value(True,cross=False)!=v
            cases += 1
    check(min(badg,badc)>0,"adversarial gauge and seam controls")
    return cases,badg,badc


def winding():
    # Exactly one vacant site in every vertical column. A consistent assignment
    # exists iff the cyclic staircase of holes has adjacent heights differing
    # by at most one and winds evenly. On four columns it cannot wind in time.
    n,m=4,8
    count=0
    for vacant in product(range(m),repeat=n):
        relations=[]
        for x,y in product(range(n),range(m)):
            if y==vacant[x]:
                continue
            for z,t in [((x+1)%n,y),(x,(y+1)%m)]:
                if vacant[z]!=t:
                    relations.append((x*m+y,z*m+t,int(y==m-1 and t==0)))
        ok=solve(n*m,relations) is not None
        steps=[(vacant[(i+1)%n]-vacant[i])%m for i in range(n)]
        check(ok==all(j in (0,1,m-1) for j in steps),"cyclic vacancy staircase")
        count+=ok
    return m**n,count


if __name__=="__main__":
    print("projector checks including r=2 countertest",projections())
    print("Q8 valid swaps, bad gauge, bad seam",gauge_swaps())
    print("vacancy staircases, consistent",winding())
    print("independent checks passed")
