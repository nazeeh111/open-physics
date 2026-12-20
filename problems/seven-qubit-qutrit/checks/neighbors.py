"""Compatibility of the three-copy moments for three adjacent erased pairs.

Every arithmetic operation on a certificate is over the integers. The same
isometry must account for the two splits, even when different logical planes
are used on different pairs.
"""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

import fivepair
from pair import translate
from planes import COLORS, digits, label
import stars
from three import check

NS = (1,3,3)
UNIT = stars.key(((0,), (0,)*3, (0,)*3))


def shadow(row, colors, pattern, w):
    c = digits(colors, 3, 2)
    word = digits(pattern, 7, 5)
    u, v = word[:2], word[2:]
    a, b = (sum(i in (1,2,4) for i in p) for p in (u,v))
    check(b == 0 and (a == 0 or c[0] != c[1]), 'spin support')
    for (x,r),(y,s) in product(translate(u).items(), translate(v).items()):
        sg = (-1)**sum(i in (1,3,4) for i in x+y)
        row[label(c,(x,y))] += sg*r*s*w


def odd(row, raw, w):
    f = tuple(raw[0])
    h = tuple(tuple(t) for t in raw[1])
    check(any(c == 0 and f[0]+sum(p[1] for i,p in enumerate(h) if i!=j) == 0
              and (f[1]+sum(p[2] for i,p in enumerate(h) if i!=j))%2 == 1
              for j,(c,u,v) in enumerate(h)), 'odd plane coefficient')
    row[f,h] += w


def link(plane, center, pattern, w):
    word = digits(pattern, 7, 5)
    for c in COLORS:
        plane[label(c, (word[:2],word[2:]))] += 20*w*2**c.count(0)
    # Choose the marked endpoint and the locations of the other two partners.
    for j in (0,1):
        for pair in combinations(range(2,7),2):
            groups = ((word[j],), (word[1-j],)+tuple(word[i] for i in pair),
                      tuple(word[i] for i in range(2,7) if i not in pair))
            center[stars.key(groups)] -= 27*w


def equation(plane, center, name, w):
    kind, *args = name
    if kind == 'plane':
        fivepair.equation(plane, args[0], w)
    elif kind == 'star':
        # This permits the spin equation at zero, since S0=0.
        # No purity restriction on the coordinates is imposed.
        stars.add_equation(center, NS, args[0], w, True)
    elif kind == 'link':
        link(plane, center, *args, w)
    elif kind == 'odd':
        odd(plane, *args, w)
    elif kind == 'shadow':
        shadow(plane, *args, w)
    elif kind == 'single':
        fivepair.scalar(plane, ('A','11',0,1), w)
    else:
        check(kind == 'spin', 'unsupported equation')
        for i in range(3):
            fivepair.scalar(plane, ('S','00',i,0), 2*w)
            fivepair.scalar(plane, ('A','11',i,0), -128*w)


def verify(data):
    plane, center = Counter(), Counter()
    for (side,lab),z,w in data['tests']:
        check(type(w) is int and w>0, 'positive multiplier')
        if side == 'plane':
            fivepair.positive(plane, lab, z, w)
        else:
            check(side == 'star', 'unsupported test')
            stars.add_test(center, NS, lab, z, w)
    for name,w in data['eq']:
        check(type(w) is int, 'signed multiplier')
        equation(plane, center, name, w)
    p = {label(c,(a,b)) for c,a,b in product(COLORS,stars.words(2),stars.words(5))}
    t = {stars.key(u) for u in product(*(stars.words(n) for n in NS))}
    check(set(plane)<=p and len(p-{None})==1684, 'plane coordinates')
    check(set(center)<=t and len(t-{None})==690, 'center coordinates')
    c = plane[fivepair.ONE] + center[UNIT]
    r = sum(abs(plane[k]) for k in p-{None,fivepair.ONE})
    r += sum(abs(center[k]) for k in t-{None,UNIT})
    check(c + r < 0, 'three neighbors contradiction')
    return c, r


def main():
    data = json.loads(Path(__file__).with_suffix('.json').read_text())
    c,r = verify(data)
    print('Three incident erasures,',len(data['tests']),'tests,',
          len(data['eq']),'equations. Constant',c,'remainder',r,flush=True)


if __name__ == '__main__':
    main()
