"""Rank and measurement bounds for a balanced split of the encoding tensor."""
from collections import Counter
from itertools import product
import json
from math import factorial, prod
from pathlib import Path

from stars import add_equation, add_test, key, splitrow, weight, words
from three import check

NS = (3,4)
# name, requires purity, coefficients on (q_B,q_A,e_B), strict upper bound
GOALS = (
    ('fourcut',False,(1,0,0),1440),
    ('fourpure',True,(1,0,0),1041),
    ('fourthird',True,(7,0,-1),2995),
    ('fourplane',True,(2,-1,0),1924),
)
UNIT = key(((0,)*3,(0,)*4))


def cube():
    # e_B = 256 tr(rho_B^3). Ordered pairs of four-qubit Paulis.
    row = Counter()
    for w in words(4):
        n = factorial(4)//prod(factorial(w.count(j)) for j in range(5))
        row[key(((0,)*3,w))] += n*prod((1,3,3,3,6)[i] for i in w)
    check(sum(row.values()) == 256**2,'third moment count')
    return row


def target(c):
    b,a,h = c
    row = Counter()
    for j in range(1,5):
        for k,v in splitrow(NS,'A',(0,j)).items():
            row[k] += b*v
    for i in range(1,4):
        for k,v in splitrow(NS,'A',(i,0)).items():
            row[k] += a*v
    for k,v in cube().items():
        row[k] += h*v
    return row


def verify(data,pure,c,bound):
    check(tuple(data['split']) == NS and data['pure'] is pure,'balanced hypotheses')
    den = int(data['den'])
    check(den>0,'balanced denominator')
    row = Counter({k:v*den for k,v in target(c).items()})
    for label,z,m in data['tests']:
        add_test(row,NS,label,z,int(m))
    for label,m in data['eq']:
        add_equation(row,NS,label,int(m),pure)
    valid = {key(w) for w in product(words(3),words(4))}-{None}
    row.pop(None,None)
    check(set(row)<=valid,'balanced labels')
    if pure:
        valid = {k for k in valid if all(weight(k,j) not in (1,2) for j in range(3))}
    check(len(valid) == (192 if pure else 310),'balanced count')
    upper = row[UNIT]+sum(abs(row[k]) for k in valid-{UNIT})
    print(len(valid),'variables,',len(data['tests']),'tests,',len(data['eq']),
          'equations, upper',upper,'/',den,flush=True)
    check(1000*upper < bound*den,'balanced sign')
    return upper,den


if __name__=='__main__':
    for name,pure,c,bound in GOALS:
        print(name,flush=True)
        verify(json.loads(Path(__file__).with_name(name+'.json').read_text()),pure,c,bound)
