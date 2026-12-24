"""Re-expand the three-projector certificate with Pauli arithmetic.

This calculation does not use the one-site swap matrix or the determinant
formulas of the primary verifier to generate a row.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))

from compare import (Counter, cache, check, clean, coordinate, group, translate, scalar,
                     I, P, R, json, NEW, product, gcd)
import support


@cache
def project(symbol,d):
    if symbol=='P':
        return [(0,3)]
    if symbol=='X':
        return [(1,5)]
    if symbol=='Q':
        return [(2,66)]
    if symbol=='S':
        return [(2,66),(0,-3)]
    unit = [] if d else [(0,128)]
    if symbol=='I':
        return unit
    check(symbol=='T', 'unexpected letter')
    return unit+[(1,-5),(2,-66)]


@cache
def terms(labels,w):
    if w.count(4)%2:
        return ()
    d = [sum(t in axes for t in w) for axes in ((1,2,4),(1,3,4),(2,3,4))]
    result = Counter()
    for u,v,y in product(*(project(tag,h) for tag,h in zip(labels,d))):
        i = coordinate((u[0],v[0],y[0]),w)
        result[i] += u[1]*v[1]*y[1]
    return tuple(clean(result).items())


def add(row,labels,x,scale=1):
    for w,m in x.items():
        for j,t in terms(labels,w):
            row[j] += scale*m*t


def normalize(row):
    row = clean(row)
    g = gcd(*row.values())
    return {k:t//g for k,t in row.items()}


def relation(op,s):
    a,b,c = op
    w = tuple(map(int,s))
    d = sum(i in (1,2,4) for i in w)
    check(d==0 or (d<=2 and op[:2]=='PP') or (d==1 and op[:2] in ('PX','PT')),
          'slot not constrained')
    x = Counter()
    # translate fixes an unsigned XYZ output. The skew basis matrix
    # changes the sign of a coefficient with one alternating site.
    add(x,op,translate(w),(3 if a==b=='P' else 1)*(-1)**w.count(4))
    if a==b:
        if a=='P':
            add(x,op,{w:1},-128)
        else:
            add(x,'I'+a+c,{w:1},-1)
    return normalize(x)


@cache
def matrix(name,r,j):
    d = 1+r-2*j
    n = d*(3 if name[0]=='c' else 1)
    H = [[Counter() for _ in range(n)] for _ in range(n)]
    def update(labels,g,scale=1,i=0,k=0):
        for (a,b),pol in group(g,name[0]!='m',7,r,j).items():
            add(H[d*i+a][d*k+b],labels,pol,scale)
    tag,s = name[0],name[1:]
    if tag=='c':
        for i,k in product(range(3),repeat=2):
            update('PXQ'[k]+'PXQ'[i]+s,P,1,i,k)
    elif tag=='m':
        update(s,I)
    elif tag=='q':
        update(s if len(s)==3 else s+s[-1],I)
    else:
        k = {'P':3,'X':5}[s[0]]
        if tag=='b':
            update(s[0]+s,I,k)
            update(s[0]+s,P,-1)
        else:
            check(tag=='t','test family')
            for c,g in zip((k*k-1,-k,-k,1,1),(I,P,R,(2,0,1),(1,2,0))):
                update(s*3,g,c)
    return [[clean(x) for x in line] for line in H]


def ray(name,r,j,z):
    H = matrix(name,r,j)
    check(len(H)==len(z),'vector size')
    out = Counter()
    for i,x in enumerate(z):
        for m,y in enumerate(z):
            if x*y:
                b = x*y
                for w,t in H[i][m].items():
                    out[w] += b*t
    return normalize(out)


def verify():
    doc = json.loads((NEW/'support.json').read_bytes())
    a = Counter()
    scalar(a,'B',0,1,2,5,3)
    scalar(a,'B',2,1,1,5,66)
    check(clean(a)==support.energy(),'objective')
    total = Counter({k:-doc['scale']*v for k,v in clean(a).items()})
    for op,s,m in doc['equations']:
        x = relation(op,s)
        check(x==support.relation(op,s),('swap',op,s))
        total.update({k:m*v for k,v in x.items()})
    for i,(name,r,h,y,m) in enumerate(doc['positive']):
        x = ray(name,r,h,y)
        check(x==support.positive(name,r,h,tuple(y)),('probe',i))
        total.update({k:m*v for k,v in x.items()})
    val = total.pop(coordinate((0,0,0),(0,)*7))
    radius = sum(map(abs,total.values()))
    check((val,radius)==(doc['value'],doc['radius']),'full signed row')
    check(-20000*(val+radius)>128*doc['scale']>0,'energy margin')
    print('Pauli expansion matched',len(doc['equations']),'equalities and',
          len(doc['positive']),'probes. The exact energy margin is positive.')


if __name__=='__main__':
    verify()
