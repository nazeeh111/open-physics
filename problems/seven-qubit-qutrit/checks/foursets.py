"""Exact three-copy tests with one or two specified four-site sets."""
from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from math import factorial,prod
from pathlib import Path
import json
from pair import translate
from stars import words,key,splitrow,add_test
from three import check


def parts(ns,w):
    u=[]
    for n in ns:
        u.append(w[:n])
        w=w[n:]
    return tuple(u)


def swap(k):
    def flip(v):
        return v[:1]+(v[2],v[1])+v[3:]
    return flip(k[:-3])+tuple(sorted(flip(v) for v in k[-3:]))


def upper(data,ns,extra,objective,exchange=False):
    t=Counter(objective)
    for label,z,c in data['tests']:
        check(type(c) is int,'test weight')
        add_test(t,ns,label,z,c)
    for code,c in data['eq']:
        check(len(code)==7 and set(code)<=set('01234') and type(c) is int,'equation')
        word=parts(ns,tuple(map(int,code)))
        p=tuple(sum(i in (1,2,4) for i in v) for v in word)
        if sum(p)>2:
            check(p in extra,'uncertified support')
        t[key(word)]-=128*c
        for terms in product(*(translate(v).items() for v in word)):
            h,u=zip(*terms)
            t[key(h)]+=3*c*prod(u)
    t.pop(None,None)
    if exchange:
        check(ns[1]==ns[2] and not extra,'group exchange')
        out=Counter()
        for k,v in t.items():
            out[min(k,swap(k))]+=v
        t=out
    check(len(t)>0 and all(type(v) is int for v in t.values()),'integer coefficients')
    c=t.pop(key(tuple((0,)*n for n in ns)),0)
    return c+sum(abs(a) for a in t.values())


def two(data,j):
    # After averaging over the exchange of T and U, both defects
    # equal the mean of the original two. No additional KL rows.
    check(j in (1,2,3),'intersection size')
    ns=tuple(n for n in (j,4-j,4-j,j-1) if n)
    target=(j,4-j,0,0)[:len(ns)]
    den=10**56
    obj={k:-v*(den//128) for k,v in splitrow(ns,'D',target).items()}
    u=upper(data,ns,[],obj,exchange=True)
    check(-100000*u>(670,40190,23600)[j-1]*den,'two-set lower bound')
    print('intersection',j,len(data['tests']),len(data['eq']),u)
    return Fraction(-2*u,den)


def cubic():
    out=Counter()
    for w in words(4):
        if w.count(4)%2 or any(sum(i not in (0,t) for i in w)%2 for t in [1,2,3]):
            continue
        n=factorial(4)//prod(factorial(w.count(h)) for h in range(5))
        n*=3**sum(i in (1,2,3) for i in w)*6**w.count(4)
        out[key(((0,0,0),w))]+=n
    return out


def slopes(data):
    ns=(3,4)
    den=10**54
    a=Counter()
    for i in [2,4]:
        a.update(splitrow(ns,'A',(0,i)))
    r=upper(data['1000'],ns,[(0,4)],{k:v*den for k,v in a.items()})
    check(1000*r<1256*den,'second moment bound')
    print('even mass',len(data['1000']['tests']),len(data['1000']['eq']),r)
    a[key(((0,0,0),(0,0,0,0)))]+=1
    intervals=[Fraction(1,12),Fraction(11,100),Fraction(12,100),Fraction(135,1000),
               Fraction(141,1000)]
    for j,(s,b) in enumerate([(195,9160),(225,12522),(255,16102),(375,32055)]):
        obj=Counter({k:v*(den//16000)*s for k,v in a.items()})
        for k,v in cubic().items():
            obj[k]-=v*(den//256)
        f=data[str(s)]
        r=upper(f,ns,[(0,4)],obj)
        check(10**6*r<b*den,'slope bound')
        for x in intervals[j:j+2]:
            check(1000*s*x-b-10**6*x*x>70,'secant endpoint')
        print('slope',s,len(f['tests']),len(f['eq']),r)


def count_sets():
    # For each threshold s the allowed intersection sizes are those
    # for which the pair certificate does not preclude two defects <= s.
    sets=list(map(set,combinations(range(7),4)))
    def largest(left,allowed):
        return max((1+largest([t for t in left[pos+1:] if len(a&t) in allowed],
                              allowed) for pos,a in enumerate(left)),default=0)
    for allowed,bound in [(set(),1),({1},2),({1,3},5)]:
        check(largest(sets,allowed)==bound,'exception count')


if __name__=='__main__':
    root=Path(__file__).resolve().parent
    t=json.loads((root/'overlap.json').read_text())
    for j in range(1,4):
        two(t[str(j)],j)
    slopes(json.loads((root/'slopes.json').read_text()))
    count_sets()
