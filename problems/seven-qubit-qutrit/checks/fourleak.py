"""Quantitative four-site leakage in each two-dimensional subcode."""
from collections import Counter
from itertools import permutations, product
import json
from math import comb, gcd
from pathlib import Path

from cubic import parity
from pair import translate
from planes import COLORS, ZERO, digits, factor, label as raw_label
from functools import cache
from stars import coefficient, contract, words
from three import I, P, R, check

NS = (3, 4)


@cache
def label(c, parts):
    # Both densities have the same coefficients on supports of size at most two.
    z = tuple(0 if sum(y not in (0,3-j) for a in parts for y in a) <= 2 else h
              for j,h in enumerate(c))
    return raw_label(z,parts)


ONE = label(ZERO, ((0,)*3,(0,)*4))


def scalar(row, lab, w):
    tag, colors, i, j = lab
    a, b = digits(colors, 2, 2)
    check(i in range(4) and j in range(5) and
          (tag in ('A', 'D', 'S') if a == b else tag in ('B', 'S')),
          'split scalar')
    for u, v in product(range(4), range(5)):
        key = label((a,b,0), ((1,)*u+(0,)*(3-u), (1,)*v+(0,)*(4-v)))
        count = comb(3,u)*comb(4,v)*3**(u+v)
        k = coefficient(3,i,u)*coefficient(4,j,v)
        d = int((i,j) == (u,v))
        value = {'A':d, 'D':(2-a)*k-128*d, 'B':k, 'S':(-1)**(u+v)*k}[tag]
        row[key] += w*count*value


def equation(row, name, w):
    kind, colors, pattern, divisor = name
    c = digits(colors, 3, 2)
    word = digits(pattern, 7, 5)
    parts = word[:3], word[3:]
    key = label(c, parts)
    low = sum(i in (1,2,4) for i in word) <= 2
    coefs = Counter()
    if kind == 'e':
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
    check(0 <= 2*k <= r <= 3 and 0 <= 2*l <= s <= 4, 'split sizes')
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


def verify(data):
    check(data['pure'] is False and tuple(data['split']) == NS, 'plane hypotheses')
    d = int(data['den'])
    check(d > 0 and d%128 == 0, 'scale')
    row = Counter()
    # The scalar D rules are scaled by 128.
    for j in (3,4):
        scalar(row, ('D','00',0,j), -(d//128))
    for lab,z,w in data['tests']:
        positive(row, lab, z, int(w))
    for name,w in data['eq']:
        equation(row, name, int(w))
    keys = {label(c,(u,v)) for c,u,v in product(COLORS,words(3),words(4))}
    check(set(row) <= keys and len(keys-{None}) == 1645, 'plane moments')
    rest = sum(abs(w) for k,w in row.items() if k not in (ONE,None))
    lower = -row[ONE]-rest
    print('1645 variables,',len(data['tests']),'tests,',len(data['eq']),
          'equations. Lower',lower,'/',d,flush=True)
    check(100*lower > 62*d, 'leakage sign')
    return lower,d


if __name__ == '__main__':
    verify(json.loads(Path(__file__).with_suffix('.json').read_text()))
