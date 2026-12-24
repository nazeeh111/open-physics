"""Compare the submitted rows to a second expansion using Pauli products.

The earlier paper's pair.group expands the alternating vectors in the
tensor basis. The primary checker uses determinants instead.
"""
from collections import Counter
from functools import cache
from itertools import product, combinations_with_replacement
import json
from math import comb,gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
NEW = HERE.parent / 'checks'
BASE = HERE.parent.parent / 'checks'
sys.path.insert(0,str(BASE))
from three import I, P, R
from pair import group, translate
sys.path.insert(0,str(NEW))
import cover
import gap


def check(test,where):
    if not test:
        raise ValueError(where)


def clean(row):
    return {k:n for k,n in row.items() if n and k is not None}


@cache
def coordinate(c,w):
    a,b,d,h = (w.count(i) for i in (1,2,3,4))
    if h%2:
        return None
    t = a+b+d+h
    return h,tuple(sorted((col if t!=m else 0,m) for col,m in zip(c,(d,b,a))))


def primitive(row):
    row = clean(row)
    if not row:
        return ()
    m = gcd(*row.values())*(1 if row[min(row)]>0 else -1)
    return tuple(sorted((k,n//m) for k,n in row.items()))


def equations(rank,pure):
    rows = set()
    for c in product(range(2),repeat=3):
        x,y,_ = c
        for w in combinations_with_replacement(range(5),7):
            weight = sum(h in (1,2,4) for h in w)
            if weight and (x!=y or weight>(2 if not x else 7 if rank==1 else 0)):
                continue
            d = 1 if x!=y else (rank if x else 3)
            r,s = Counter(),Counter()
            if x==y:
                r[coordinate(c,w)] -= 128
            flip = not weight and x==y and (rank==1 if x else pure)
            for v,n in translate(w).items():
                k = coordinate(c,v)
                r[k] += d*n
                if flip:
                    s[k] += n*(-1)**sum(z in (1,3,4) for z in v)
            rows.add(primitive(r))
            rows.add(primitive(s))
    return rows


def kraw(n,r,h):
    return sum((-1)**i * 3**(r-i) * comb(h,i)*comb(n-h,r-i) for i in range(r+1))


def scalar(row,name,i,j,w,rank,scale=1):
    for h in range(8):
        t = kraw(7,w,h)
        a = int(h==w)
        b = {'A':a,'B':t,'S':(-1)**h*t,'D':(rank if i else 3)*t-128*a}[name]
        row[coordinate((i,j,0),(0,)*(7-h)+(1,)*h)] += scale*comb(7,h)*3**h*b


def expand(spec,rank):
    row = Counter()
    if len(spec)==4:
        scalar(row,*spec,rank)
        return clean(row)
    (name,digits,r,k),z = spec
    if name=='A':
        for i,j in product(range(2),repeat=2):
            scalar(row,'A',i,j,r,rank,z[i]*z[j])
        return clean(row)
    h = r+1-2*k
    ops = [I,P,R,(1,2,0),(2,0,1)]
    weights = {'m':[1],'q':[1],'c':[0,1],'b':[3,-1],'d':[rank,-1],
               't':[8,-3,-3,1,1], 'u':[rank**2-1,-rank,-rank,1,1]}
    for g,b in zip(ops,weights[name]):
        if not b:
            continue
        for (i,j),poly in group(g,name!='m',7,r,k).items():
            c = tuple(map(int,digits))
            for x,y in product(range(2 if name=='c' else 1),repeat=2):
                u = z[i+x*h]*z[j+y*h]*b
                if u:
                    slot = (y,x,*c) if name=='c' else c
                    for w,a in poly.items():
                        row[coordinate(slot,w)] += u*a
    return clean(row)


def compare_cover():
    count = 0
    for name,(pure,rank,penalty,_) in cover.cases.items():
        eq = {primitive(x) for x in cover.equalities(pure,rank)}
        check(equations(rank,pure)==eq,('equations',name))
        target = Counter()
        for w in (1,2):
            scalar(target,'A',0,0,w,rank,128*penalty)
            scalar(target,'B',0,1,w,rank,3)
        check(clean(target)==cover.target_form(penalty),('objective',name))
        tests = json.loads((NEW/(name+'.json')).read_bytes())['tests']
        for i,(_,t) in enumerate(tests):
            check(expand(t,rank)==cover.test_row(t,rank),('positive',name,i))
            count += 1
        print('Pauli calculation',name,len(eq-{()}),'distinct nonzero equations and',len(tests),'directions',flush=True)
    check(count==610,'total number of directions')


def expected(q,w,i,j,letter):
    # Tabulated marked-qubit transform, independent of gap.trace_half.
    s = 1 if q=='B' else -1
    out = Counter()
    for k in range(7):
        p,r = min(i,j),max(i,j)
        A = [('I',k,p,r),('Z',k,p,r),('X',k,p,r),('C',k,i,j),('C',k,j,i)]
        v = {'II':[1,s,2*s,0,0],'ZZ':[1,s,-2*s,0,0],'XX':[1,-s,0,0,0],
             'IZ':[0,0,0,s,1],'ZI':[0,0,0,s,1],'XY':[0,0,0,-s,1]}[letter]
        for t,m in zip(A,v):
            out[t] += kraw(6,w,k)*s**k*m
    return clean(out)


def compare_gap():
    n = 0
    nonzero = 0
    for q,w,i,j,ab in product('BU',range(7),range(4),range(4),('II','ZZ','XX','IZ','ZI','XY')):
        v = gap.transition(q,w,i,j,*ab)
        z = expected(q,w,i,j,ab)
        check(z==v,(q,w,i,j,ab))
        n += 1
        if ab=='XY' and v:
            nonzero += 1
            check({k:-x for k,x in z.items()}!=v,'transverse sign control')
    check(n==1344 and nonzero>0,'transition coverage')
    print(n,'transition rows including',nonzero,'nonzero transverse entries.',flush=True)


if __name__=='__main__':
    compare_gap()
    compare_cover()
