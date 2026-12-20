"""Three-copy certificate for the auxiliary word at a pure erasure.
All coefficients are integers. Colors 0, 1, 2 have respective ranks 2, 1, 1.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product
import json
from math import comb
from pathlib import Path

from cubic import parity
from pair import translate
from planes import ZERO, digits, factor, label
from stars import coefficient, contract, words
from three import I, P, R, check

NS = (2,5)
ONE = label(ZERO, ((0,)*2,(0,)*5))
RANK = (2,1,1)


@cache
def allowed(key):
    if key is None:
        return False
    f, h = key
    for j,(c,_,_) in enumerate(h):
        a,b = (f[n]+sum(t[n+1] for i,t in enumerate(h) if i!=j) for n in (0,1))
        if c == 0 and a == 0 and b%2:
            return False
        if 0 < a+b <= 2 and (c != 2 or a*b == 0):
            return False
    return True


def scalar(row,lab,w):
    tag,colors,i,j = lab
    x,y = digits(colors,2,3)
    check(0<=i<=2 and 0<=j<=5 and
          (tag in ('A','D','S') if x==y else tag in ('B','S')),
          'scalar type')
    for a,b in product(range(3),range(6)):
        k = label((x,y,0), ((1,)*a+(0,)*(2-a), (1,)*b+(0,)*(5-b)))
        t = coefficient(2,i,a)*coefficient(5,j,b)
        d = int((a,b)==(i,j))
        mult = comb(2,a)*comb(5,b)*3**(a+b)
        f = {'A':d,'B':t,'S':(-1)**(a+b)*t,'D':RANK[x]*t-128*d}[tag]
        row[k] += w*mult*f


def support(mode,x,y,a,b):
    if mode == 'e':
        if x==y:
            return x!=0 or a+b<=2 or (a==0 and b%2==0)
        if {x,y}=={1,2}:
            return a==0 and b%2==0
        return a+b<=2 and not (2 in (x,y) and a==0 and b==1)
    check(mode=='s','unknown Fourier equation')
    if x==y==0:
        return b==0 and a<=1
    if x==y:
        return a+b==0
    if {x,y}=={1,2}:
        return a+b<=1
    return b==0 or (2 in (x,y) and a==0 and b==1)


def equation(row,lab,w):
    if lab == ['link']:
        scalar(row, ('S','02',1,1), w)
        scalar(row, ('S','01',1,1), -w)
        return
    mode,colors,pattern = lab
    c = digits(colors,3,3)
    x,y,z = c
    word = digits(pattern,7,5)
    u,v = word[:2], word[2:]
    a,b = (sum(d in (1,2,4) for d in p) for p in (u,v))
    h = label(c,(u,v))
    if mode == 'n':
        check(x==0 and a+b==0,'trace equation')
        row[h] += w
        row[label((1,y,z),(u,v))] -= w
    elif mode == 'b':
        check(x==2 and a==0,'retained reduction')
        row[h] += w
        row[label((1,y,z),(u,v))] -= (-1)**b*w
    elif mode == 't':
        check(c==ZERO,'rank equation')
        for g in permutations(range(3)):
            for (p,r),(q,s) in product(factor(g,u).items(),factor(g,v).items()):
                row[label(c,(p,q))] += w*parity(g)*r*s
    else:
        check(support(mode,x,y,a,b),'Fourier support')
        t = 1
        if mode=='e' and x==y:
            t = RANK[x]
            row[h] -= 128*w
        for (p,r),(q,s) in product(translate(u).items(),translate(v).items()):
            sg = (-1)**sum(j in (1,3,4) for j in p+q) if mode=='s' else 1
            row[label(c,(p,q))] += w*sg*t*r*s


def positive(row,lab,z,w):
    check(type(w) is int and w>0 and all(type(v) is int for v in z),
          'test weight or vector')
    if lab[0] in ('A','D','B','S'):
        check(z==[1], 'scalar vector')
        scalar(row,lab,w)
        return
    tag,colors,r,h,s,k = lab
    check(0<=2*h<=r<=2 and 0<=2*k<=s<=5,'test indices')
    n,m = r-2*h+1,s-2*k+1
    def add(c,g,flip,t=1,a=0,b=0):
        outer = [z[(a*n+i)*m+u]*z[(b*n+j)*m+v]
                 for i,j,u,v in product(range(n),range(n),range(m),range(m))]
        contract(NS, ((r,h),(s,k)), g, flip, outer, t*w, row, lambda p:label(c,p))
    if tag=='cup':
        l = digits(colors,1,3)[0]
        check(len(z)==3*n*m,'stacked vector length')
        for i,j in product(range(3),repeat=2):
            add((i,j,l),P,True,a=j,b=i)
        return
    check(tag in ('m','q') and len(z)==n*m,'vector length')
    c = digits(colors,3,3)
    if tag=='m':
        add(c,I,False)
    elif c==ZERO:
        for g,t in [(I,3),(P,-2),(R,-2),((1,2,0),1),((2,0,1),1)]:
            add(c,g,True,t)
    elif c[0] in c[1:]:
        check(c[0]==0, 'repeated label in transposed test')
        add(c,I,True,2)
        add(c,P if c[0]==c[1] else R,True,-1)
    else:
        add(c,I,True)


def verify(data):
    row = Counter()
    for lab,z,w in data['tests']:
        positive(row,lab,z,w)
    for lab,w in data['eq']:
        check(type(w) is int,'equation weight')
        equation(row,lab,w)
    keys = {label(c,(a,b)) for c in product(range(3),repeat=3)
            for a,b in product(words(2),words(5))}
    check(set(row)<=keys, 'unknown coordinate')
    keys = {k for k in keys if allowed(k)}
    check(len(keys)==3134 and ONE in keys,'coordinate count')
    c = row[ONE]
    r = sum(abs(row[h]) for h in keys-{ONE})
    check(c+r<0,'auxiliary word contradiction')
    return c,r


def main():
    data = json.loads(Path(__file__).with_suffix('.json').read_text())
    c,r = verify(data)
    print('Auxiliary word,',len(data['tests']),'tests,',len(data['eq']),
          'equations. Constant',c,'remainder',r,flush=True)


if __name__ == '__main__':
    main()
