"""Finite search cutoff for robust products over all bounded common lifts.

Call cutoff(roots, blocks) with rational pairs (a,b) and blocks of one-based
label numbers. A certificate stores squared heights, so no square roots
need to be computed. Run python3 -BSO tail.py for examples and self-checks.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
import json


def require(flag, reason):
    if not flag:
        raise ArithmeticError(reason)


def rational(t):
    require(type(t) in (Q,int,str), 'use rational input')
    return Q(t)


def checked(roots, blocks):
    sites = tuple((rational(a), rational(b)**2) for a,b in roots)
    labels = tuple(tuple(g) for g in blocks)
    indices = [i for g in labels for i in g]
    require(sites and all(type(i)==int for i in indices) and
            sorted(indices)==list(range(1,len(sites)+1)), 'not a partition')
    return sites, labels


def squared(sites, x, w, block):
    return prod((x-sites[i-1][0])**2+sites[i-1][1]+w for i in block)


def differential(sites, x, z, block):
    # The product and its two ordinary partial derivatives in x,z.
    v, u, t = 1, 0, 0
    for i in block:
        a, b2 = sites[i-1]
        l = z-2*a*x+a*a+b2
        v, u, t = v*l, u*l-2*a*v, t*l+v
    return v, u, t


def cutoff(roots, blocks):
    sites, labels = checked(roots, blocks)
    weights = Counter(sites)
    n, r = len(sites), len(weights)
    all_labels = tuple(range(1,n+1))
    if len({a for a,b2 in sites})==1:
        return dict(unit='common real coordinate')
    for J in labels:
        counts = Counter(sites[i-1] for i in J)
        if any(n*counts[s]!=len(J)*m for s,m in weights.items()):
            break
    else:
        return dict(unit='proportional multiplicities')
    D = max((1+abs(a))**2+b2 for a,b2 in sites)
    for i in range(1,r):
        x = Q(2*i,r)-1
        for j in range(1,r):
            z = D+1+Q(j,r)
            A, ax, az = differential(sites,x,z,J)
            P, px, pz = differential(sites,x,z,all_labels)
            det = ax*pz-az*px
            if not det:
                continue
            dx, dz = (pz+az)/det, -(px+ax)/det
            step = 1/max(Q(1),abs(dx),abs(dz))
            while True:
                u = x+step*dx
                w = z+step*dz-u*u
                if -1<u<1 and w>0:
                    B = squared(sites,u,w,J)
                    if A<B and squared(sites,u,w,all_labels)<P:
                        break
                step /= 2
            rho = B/A
            H = D
            while (1+D/H)**n>=rho:
                H *= 2
            return dict(block=J, first=(x,z-x*x), second=(u,w),
                        squared_lower=rho, squared_cap=H)
    raise ArithmeticError('no nonzero Jacobian on interpolation grid')


def verify(roots, blocks, cert):
    sites, labels = checked(roots, blocks)
    n = len(sites)
    if 'unit' in cert:
        parallel = len({a for a,b in sites})==1
        uniform = all(n*sum(sites[i-1]==s for i in g)==len(g)*sites.count(s)
                      for g in labels for s in set(sites))
        require(cert == dict(unit='common real coordinate') and parallel or
                cert == dict(unit='proportional multiplicities') and uniform,
                'false unit cost')
        return
    D = max((x-a)**2+b2 for a,b2 in sites for x in (-1,1))
    J = cert['block']
    x, v = map(rational,cert['first'])
    y, w = map(rational,cert['second'])
    rho = rational(cert['squared_lower'])
    H = rational(cert['squared_cap'])
    require(J in labels and -1<=x<=1 and -1<=y<=1 and x!=y and
            0<v<H and 0<w<H, 'invalid lift')
    all_labels = tuple(range(1,n+1))
    require(squared(sites,x,v,all_labels)>
            max(D**n,squared(sites,y,w,all_labels)), 'full level')
    require(squared(sites,y,w,J)>=rho*squared(sites,x,v,J),
            'false lower bound')
    require((1+D/H)**n<rho, 'cutoff too low')


def examples():
    pairs = [(0,1),(0,3),(1,1),(1,1),(-1,1)]
    for roots, blocks, unit in [
        (pairs[:2], ((1,), (2,)), True),
        (pairs*2, (range(1,6), range(6,11)), True),
        (pairs, ((1,2), (3,4,5)), False),
        ([(1,0),(-1,0)], ((1,), (2,)), False),
        ([(0,5),(3,4),(-3,4)], ((1,), (2,), (3,)), False),
        ([(0,0),('1/100',0),(0,'-1/5')], ((1,), (2,3)), False),
    ]:
        cert = cutoff(roots,blocks)
        check_unit = 'unit' in cert
        require(check_unit==unit, 'wrong classification')
        verify(roots,blocks,cert)
    rows = json.loads(Path(__file__).with_name('band.json').read_text())['sites']
    roots = [(row[0],0 if len(row)==2 else row[1]) for row in rows]
    results = []
    for rest in combinations(range(2,9),3):
        J = (1,)+rest
        blocks = (J,tuple(i for i in range(1,9) if i not in J))
        cert = cutoff(roots,blocks)
        verify(roots,blocks,cert)
        results.append(cert['squared_cap'])
        if J==(1,4,5,8):
            print('Cutoff witness for 1458')
            print(json.dumps(cert, default=str, indent=2))
    print('Verified',len(results),'allocations with squared cutoff at most',max(results))
    for cert in [dict(unit='common real coordinate'),
                 dict(unit='proportional multiplicities'),
                 dict(cert,squared_cap=1),dict(cert,squared_lower=2**100),
                 dict(cert,first=cert['second'])]:
        try:
            verify(roots,blocks,cert)
        except ArithmeticError:
            continue
        raise ArithmeticError('false certificate passed')
    print('Six structural examples and five negative controls passed')


if __name__=='__main__':
    examples()
