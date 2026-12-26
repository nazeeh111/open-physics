"""Replay the support exclusions in the signed Pauli basis.

This file imports no routine from the primary checker. A test uses all
Pauli shifts X^f Z^g on at most two sites. The order of X and Z affects
a whole row by at most a sign, irrelevant for homogeneous equations.
"""
import json
from itertools import combinations
from math import gcd
from pathlib import Path

CUBE = range(128)
BITS = tuple(2**k for k in range(7))
DIAG = (0,) + BITS + tuple(a+b for a,b in combinations(BITS,2))
PAULIS = [(f,g) for f in CUBE for g in CUBE if (f|g).bit_count() <= 2]
EXCEPTION = (0,3,12,48,63,85,86,89,101,106)


def check(value, reason):
    if not value:
        raise ArithmeticError(reason)


def sign(g, i):
    return 1-2*((g&i).bit_count() % 2)


def diff(a, b, i):
    """Remove column i of a, using b. Keep a primitive integer row."""
    x, y = b[i], a[i]
    d = gcd(x,y)
    x //= d
    y //= d
    c = {j: x*t for j,t in a.items()}
    for j,t in b.items():
        c[j] = c.get(j,0)-y*t
        if c[j] == 0:
            del c[j]
    if c:
        d = gcd(*c.values())
        if d != 1:
            c = {j: t//d for j,t in c.items()}
    return c


def solve(matrix):
    # Insert rows in increasing order of length and use the largest
    # surviving column as pivot. Back reduction exposes all unit rows.
    table = {}
    for a in sorted(matrix, key=len):
        while a:
            i = max(a)
            if i not in table:
                table[i] = a
                break
            a = diff(a,table[i],i)
    for i in sorted(table):
        for j in sorted(table[i].keys() & table.keys()):
            if j < i and j in table[i]:
                table[i] = diff(table[i],table[j],j)
    return table


def forced(matrix):
    return {i for i,t in solve(matrix).items() if len(t)==1}


def affine(S):
    # Maximal pivot order with negated labels selects the first
    # lexicographic basis, independently of the input row order.
    spans = solve([{ -x: sign(g,x) for x in S} for g in (0,)+BITS])
    return {-i for i in spans}


def constraints(S):
    return [[(x, x^f, sign(g,x)) for x in S] for f,g in PAULIS]


def eliminate(E, Y, extra=None):
    # The first pass in a chosen direction can work even without
    # normalizing any of the nonzero amplitudes.
    group = (lambda x: x) if extra is None else (
        lambda x: x if x in extra else -1)
    while Y:
        T = [{(y,group(x)): v for x,y,v in row if y in Y} for row in E]
        killed = {y for y,_ in forced(T)}
        if not killed:
            break
        Y = Y-killed
    return Y


def trim(Y):
    while Y:
        kill = forced([{y:sign(g,y) for y in Y} for g in DIAG])
        if not kill:
            break
        Y = Y-kill
    return Y


def basis(S, extra):
    R = set(S)-set(extra)
    check(len(R)==8 and len(affine(R))==8, 'non-basis')


def diagonal(f,x):
    check(len(f)==29 and all(type(a) is int for a in f), 'invalid coefficients')
    return sum(sign(i,x)*a for i,a in zip(DIAG,f))


def separate(S,Y,E,recipes):
    t = [0]*len(S)
    for kill,charts,f in recipes:
        U = set(Y)
        if kill is not None:
            U.discard(kill)
            U = eliminate(E,U)
        for chart in charts:
            basis(S,chart)
            U = eliminate(E,U,chart)
        check(all(diagonal(f,u)<=0 for u in U), 'direction sign')
        t = [v+diagonal(f,s) for v,s in zip(t,S)]
    return t


def exception(S,Y,E,labels):
    # Linear multiplier check for (a-4)y_1=0. In the Pauli system
    # the 21 pair shifts each have four character rows. Transforming
    # one shift at a time recovers individual oriented transitions.
    Q = sorted(y for y in CUBE if all(sign(p,y)==s
               for p,s in zip([67,76,112],[-1,-1,1])))
    check(len(Q)==16 and set(Q)<=Y, 'wrong block')
    basis(S,(63,106))
    columns = []
    for row in E:
        columns.append({(x if x in (63,106) else -1,y):c for x,y,c in row if y in Y})
    check(not eliminate(E,Y-{Q[1]},(63,106)) & set(Q),'unforced coordinate')
    # The two columns for y_1 and a*y_1 need one extra degree.
    # Multiplication of all equations by a also creates a² and a*b.
    polys = []
    for h in columns:
        if not any(y in Q for u,y in h):
            continue
        for extra in (False,True):
            polys.append({(int(extra)+int(u==63),int(u==106),y):c
                          for (u,y),c in h.items()})
    relation = {(1,0,Q[1]):1,(0,0,Q[1]):-4}
    check(len(solve(polys))==len(solve(polys+[relation])), 'ratio relation')
    # Check closure under permuting the three groups of two coordinates.
    for i,j in combinations(range(3),2):
        def act(x):
            return sum((x>>k&1) << (k+2*(j-i) if k//2==i else
                       k+2*(i-j) if k//2==j else k) for k in range(7))
        check({act(x) for x in S}==set(S) and {act(x) for x in Y}==set(Y),
              'pair interchange')
    sectors = {tuple(sign(p,y) for p in (67,76,112)) for y in Y}
    check(sectors=={(-1,-1,1),(-1,1,-1),(1,-1,-1),(-1,-1,-1)}, 'sector list')
    check(all(sign(15,x)==1 for x in S), 'remaining parity')
    check(len(labels)==2,'bound count')
    for i,(d,h,c) in enumerate(labels):
        check(h==([1,-1]+[0]*8 if i==0 else [0,-2,0,0,1]+[0]*5), 'bound labels')
        check(type(d) is int and d>0, 'bound scale')
        lhs = separate(S,Y,E,c)
        check(all(t>=d*v for t,v in zip(lhs,h)), 'moment comparison')


def certify(S, data):
    key = ','.join(map(str,S))
    A = affine(S)
    if len(A)<8:
        return 'rank'
    charts = data['plans'].get(key,[sorted(set(S)-A)])
    E = constraints(S)
    Y = set(CUBE)
    for extra in charts:
        basis(S,extra)
        Y = trim(eliminate(E,Y,extra))
        if len(Y)<16:
            return 'dimension'
    if S==EXCEPTION:
        exception(S,Y,E,data['last'])
        return 'exception'
    if key in data['strict']:
        h = separate(S,Y,E,data['strict'][key])
        check(min(h)>=0 and max(h)>0,'missing strict inequality')
        return 'separation'
    for extra in combinations(S,len(S)-8):
        if len(affine(set(S)-set(extra)))==8:
            Y = trim(eliminate(E,Y,extra))
            if len(Y)<16:
                return 'dimension'
    raise ArithmeticError(('gap',S))


def read():
    path = Path(__file__).resolve().parent.parent/'checks'/'steps.json'
    check(len(PAULIS)==211,'Pauli count')
    return json.loads(path.read_text())
