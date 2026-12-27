"""Exact trace coefficients for a fixed qutrit comparison.

The ordered, symmetrized trace expansion here is independent of the
choice of representative in the original commutative orbit reduction.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import sys

import grams
from rectgram import load, NAMES, DIV
from localize import base_word, just_int
from ordinary import key, neg
from coefficient_route import collect_terms, require, orbit

WORDS=(('U',),('V',),('UU',),('VV',),('UV','VU'),
       ('UUV','UVU','UVU','VUU'), ('VUV','UVV','VVU','VUV'))
M=10**8


def ingredients(positions,prices):
    result=defaultdict(F)
    for i,j in positions:
        a=(1 if i==j else 2)*F(1,len(WORDS[i])*len(WORDS[j]))
        for x,y in product(WORDS[i],WORDS[j]):
            for l,r in ((x,y),(y,x)):
                if prices:
                    result['T'+l+r,False]-=a/6
                    result[l+'T'+r,False]-=a/3
                else:
                    result['T'+l+r,False]+=a/2
    return result


def layout(bounded):
    n,d=grams.positions(bounded)
    mapping=[ingredients([p],False) for p in n]+[ingredients([q],True) for q in d]
    if not bounded:mapping.append({('TVV',True):F(1),('VTV',True):F(-1)})
    return mapping


def coefficients(data):
    u,v,_=[F(k,M) for k in data['scales']]
    result=defaultdict(F)
    for q,term in zip(data['coefficients'],layout(data['id'][0]=='B'),strict=True):
        for k,c in term.items():
            s,t=k
            # val is twice normalized real trace.
            result[k]+=F(q*data['den'],2*data['common'])*c*u**(s.count("U")+2*t)*v**s.count("V")
    return result


def limits(data,ax):
    b=data['bounds']
    center=F(b[ax if len(b)==3 else 0],M)
    margin=F(b[2],M) if len(b)==3 else F()
    return -1-center-margin,1-center+margin


def profile(data,ax):
    l,h=limits(data,ax)
    t=F(data['scales'][ax],M)
    w=F(data['scales'][2],M)*DIV
    return -w*l*h,w*(l+h)*t,-w*t*t


def multiple(data):
    tests=list(coefficients(data).values())
    tests.extend(profile(data,1))
    if data['id'][0]=='B':tests.extend(profile(data,0))
    return lcm(2,*(z.denominator for z in tests))


def catalog():
    return sorted(set(k for a in (True,False) for p in layout(a) for k in p))


def unit(tail,separate):
    right=[key([i,neg(i)]) for i in range(9)]
    if separate:
        right=[r+key([j,neg(j)]) for r in right for j in range(9,12)]
    return [(k+q,x) for k,x in base_word(grams,tail) for q in right]


def check_unit(tail,separate,terms):
    expected=grams.trace('T'+tail,separate)
    other=sorted((orbit(key([*p,*(9+j for j in q)]))[0],-v)
                 for (p,q),v in expected if v)
    require(collect_terms(terms)==other,('trace',tail,separate))
    return other


def inspect(path):
    for z in 'BTU':
        checks=[]
        for n in NAMES:
            if n[0]!=z: continue
            data=load(path/(n+'.gz'))
            coeff=coefficients(data)
            m=multiple(data)
            high=max(abs(just_int(x*m)).bit_length() for x in coeff.values())
            wt=max(abs(just_int(x*m)).bit_length() for a in ([0,1] if z=='B' else [1])
                   for x in profile(data,a))
            checks.append((n,len(coeff),m,high,wt))
        print(z,len(checks),max(checks,key=lambda t:t[2]),sorted({q[2] for q in checks}),
              max(q[3] for q in checks),max(q[4] for q in checks),flush=True)
    tests=[]
    for tail,flag in catalog():
        ts=unit(tail,flag)
        res=check_unit(tail,flag,ts)
        tests.append((tail,flag,len(ts),len(res),max(abs(v) for k,v in res)))
    print(len(tests),'words',sum(q[2] for q in tests),sum(q[3] for q in tests),
          max(q[3] for q in tests),max(q[4] for q in tests),flush=True)
    print([s for s,b,*q in tests])


if __name__=='__main__':inspect(Path(sys.argv[1]))
