"""Line and two-plane bound on the two versus five split.
All coefficients are computed in the Pauli basis with Python integers.
"""
from collections import Counter
from itertools import permutations, product
import json
from math import comb, gcd
from pathlib import Path

from cubic import parity
from pair import translate
from planes import COLORS, ZERO, digits, factor, label
from stars import coefficient, contract, words
from three import I, P, R, check

NS = (2, 5)
ONE = label(ZERO, ((0, 0), (0,)*5))


def scalar(row, lab, w):
    tag, colors, i, j = lab
    a, b = digits(colors, 2, 2)
    check(i in range(3) and j in range(6) and
          (tag in ('A', 'D', 'S') if a == b else tag in ('B', 'S')),
          'split scalar')
    for u, v in product(range(3), range(6)):
        key = label((a,b,0), ((1,)*u+(0,)*(2-u), (1,)*v+(0,)*(5-v)))
        count = comb(2,u)*comb(5,v)*3**(u+v)
        k = coefficient(2,i,u)*coefficient(5,j,v)
        d = int((i,j) == (u,v))
        value = {'A':d, 'D':(2-a)*k-128*d, 'B':k, 'S':(-1)**(u+v)*k}[tag]
        row[key] += w*count*value


def equation(row, name, w):
    kind, colors, pattern, divisor = name
    c = digits(colors, 3, 2)
    word = digits(pattern, 7, 5)
    parts = word[:2], word[2:]
    key = label(c, parts)
    low = sum(i in (1,2,4) for i in word) <= 2
    coefs = Counter()
    if kind == 'n':
        check(low and c[0] == 0, 'equal means')
        coefs[key] += 1
        coefs[label((1,)+c[1:], parts)] -= 1
    elif kind == 'e':
        check(low or c[:2] == (1,1), 'Fourier equation')
        z = 1
        if c[0] == c[1]:
            z = 2-c[0]
            coefs[key] -= 128
        for (u,x),(v,y) in product(*(translate(p).items() for p in parts)):
            coefs[label(c,(u,v))] += z*x*y
    else:
        check(kind == 't' and c == ZERO, 'rank equation')
        for g in permutations(range(3)):
            for (u,x),(v,y) in product(*(factor(g,p).items() for p in parts)):
                coefs[label(c,(u,v))] += parity(g)*x*y
    coefs.pop(None, None)
    check(type(divisor) is int and divisor > 0 and
          gcd(*coefs.values()) == divisor, 'divisor')
    for k,t in coefs.items():
        row[k] += w*(t//divisor)


def positive(row, lab, z, w):
    check(w > 0 and all(type(a) is int for a in z), 'positive weight and vector')
    if lab[0] in ('A','B','D','S'):
        check(z == [1], 'scalar vector')
        scalar(row, lab, w)
        return
    tag, colors, r, k, s, l = lab
    check(0 <= 2*k <= r <= 2 and 0 <= 2*l <= s <= 5, 'split sizes')
    n, m = r-2*k+1, s-2*l+1
    def test(c, g, flip, scale=1, a=0, b=0):
        outer = [z[(a*n+i)*m+u]*z[(b*n+j)*m+v]
                 for i,j,u,v in product(range(n),range(n),range(m),range(m))]
        contract(NS, ((r,k),(s,l)), g, flip, outer, scale*w, row, lambda p:label(c,p))
    if tag == 'cup':
        h = digits(colors, 1, 2)[0]
        check(len(z) == 2*n*m, 'stacked vector')
        for i,j in product(range(2), repeat=2):
            test((i,j,h), P, True, a=j, b=i)
        return
    check(tag in ('m','q') and len(z) == n*m, 'unstacked vector')
    c = digits(colors, 3, 2)
    if tag == 'm':
        test(c, I, False)
    elif c == ZERO:
        for g,t in [(I,3),(P,-2),(R,-2),((1,2,0),1),((2,0,1),1)]:
            test(c, g, True, t)
    elif c[0] in c[1:]:
        test(c, I, True, 2-c[0])
        test(c, P if c[0] == c[1] else R, True, -1)
    else:
        test(c, I, True)


def target(row, d):
    # Negative of a12(R) - 2t + 4q + 8m(R), multiplied by d.
    scalar(row, ('A','00',1,2), -d)
    scalar(row, ('A','11',1,1), 2*d)
    for i in (1,2):
        scalar(row, ('A','11',i,0), -4*d)
    for j in (1,3,5):
        scalar(row, ('A','00',0,j), -8*d)


def verify(data):
    check(data['pure'] is False and tuple(data['split']) == NS,
          'split and hypotheses')
    d = int(data['den'])
    check(d > 0, 'denominator')
    row = Counter()
    target(row, d)
    for lab,z,w in data['tests']:
        positive(row, lab, z, int(w))
    for name,w in data['eq']:
        equation(row, name, int(w))
    keys = {label(c,(u,v)) for c,u,v in product(COLORS,words(2),words(5))}
    check(set(row) <= keys and len(keys-{None}) == 1684, 'moment labels')
    rest = sum(abs(w) for k,w in row.items() if k not in (ONE,None))
    lower = -row[ONE]-rest
    print('Two erased sites, 1684 moments,',len(data['tests']),'positive terms,',
          len(data['eq']),'equations. Lower',lower,'/',d,flush=True)
    check(10*lower > 9*d, 'odd weight bound')


if __name__ == '__main__':
    verify(json.loads(Path(__file__).with_suffix('.json').read_text()))
