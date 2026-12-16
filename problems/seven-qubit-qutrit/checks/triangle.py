"""Verify that opposite product outcomes on three sites cannot both vanish.

All calculations use integers. The first three sites are kept in a
computational basis of dimension six. The last four use Pauli patterns.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
import json
from pathlib import Path

from three import check, ops, phi, tag, times
from pair import group

alphabet=range(1,7)
triples=list(product(alphabet,repeat=3))
perms=list(permutations(range(3)))
letters=((0,0,0),(1,1,0),(1,0,1),(0,1,1),(1,1,1))


def permute(x,g):
    return tuple(x[i] for i in g)


def charge(x):
    return tuple(sum((h>>j)&1 for h in x) for j in range(3))


def flip(x,y):
    return (7-y[0],*x[1:]),(7-x[0],*y[1:])


def parity(p):
    return (-1)**sum(a>b for j,b in enumerate(p) for a in p[:j])


def mapbits(p,x):
    return sum(((x>>i)&1)<<j for j,i in enumerate(p))


maps=[[mapbits(g,i)^a for i in range(8)] for a in (0,7) for g in perms]


@lru_cache(maxsize=None)
def spatial(x,y):
    return min(tuple(h[i] for i in x+y) for h in maps)


@lru_cache(maxsize=None)
def copies(x,y):
    return [(spatial(permute(u,g),permute(v,g)),g,parity(g)*t)
            for g in perms for u,v,t in ((x,y,1),(y,x,-1))]


@lru_cache(maxsize=None)
def change(w,g):
    return tuple(sorted(letters.index(permute(letters[d],g)) for d in w))


@lru_cache(maxsize=None)
def normalize(x,y,w):
    check(charge(x)==charge(y),'charge mismatch')
    odd=w.count(4)%2
    values=[((z,change(w,g)),sign if odd else 1) for z,g,sign in copies(x,y)]
    a,b=min(values)
    return a,0 if (a,-b) in values else b


def add(row,x,y,w,c):
    if c:
        k,r=normalize(x,y,w)
        row[k]+=r*c


@lru_cache(maxsize=None)
def translate(w):
    # The swap acts on the RIGHT of the three-copy density operator.
    # This contracts the trace in the order X, U, Y, U+X+Y. Odd numbers
    # of distinct-axis sites can occur here, so the order matters.
    d={():1}
    for letter in w:
        x,y=((0,0),(1,1),(1,0),(0,1),(1,2))[letter]
        f=Counter()
        for u in range(4):
            v=u^x^y
            phase=(phi(x,y)+phi(x,u)+phi(x^u,y)-phi(u,v))%4
            check(phase%2==0 and (-1)**(phase//2)==(-1)**(phi(x,y)+phi(u,y)),
                  'right-swap phase')
            f[(tag(u,v),)]+=(-1)**(phase//2)
        d=times(d,f)
    return d


def equation(row,word,c):
    d=tuple(map(int,word))
    check(len(d)==11 and d[0]<8 and all(i in alphabet for i in d[1:7]) and
          max(d[7:])<=4,'invalid equation word')
    m=d[0]
    a,b,w=d[1:4],d[4:7],d[7:]
    check(m.bit_count()+sum(letters[i][0] for i in w)<=2 and
          not ((a[0]^b[0])&~m),'equation support')
    for u in range(8):
        if u&m:
            continue
        x=(u|(a[0]&m),*a[1:])
        y=(u|(b[0]&m),*b[1:])
        if x[0] not in alphabet or y[0] not in alphabet:
            continue
        add(row,x,y,w,-16*c)
        for v,r in translate(w).items():
            add(row,x,(y[1],y[0],y[2]),v,3*r*c)


def test(row,key,label,a,b,z):
    q=tuple(map(int,label))
    X=[s for s in triples if charge(s)==q]
    check(X and key in ops and 0<=b<=a and a+b<=4,'invalid sector')
    d=a-b+1
    n=d*len(X)
    check(z and all(len(v)==n and all(type(h) is int for h in v) for v in z),
          'invalid vector')
    # The data are columns of a factor, here expanded as a sum of squares.
    cols=list(zip(*z))
    H=[[sum(x*y for x,y in zip(v,w)) for w in cols] for v in cols]
    for mult,perm in ops[key]:
        A=group(perm,key!='a',4,a+b,b)
        for i,x in enumerate(X):
            for j,y in enumerate(X):
                u,v=(x,y) if key=='a' else flip(x,y)
                v=permute(v,perm)
                t=Counter()
                for (k,l),T in A.items():
                    h=H[i*d+k][j*d+l]
                    if h:
                        for w,r in T.items():
                            t[w]+=h*r
                for w,r in t.items():
                    add(row,u,v,w,mult*r*2**b)


def verify(path):
    data=json.loads(Path(path).read_text())
    den=int(data['den'])
    check(den>0,'invalid scale')
    row=Counter()
    for x in triples:
        add(row,x,x,(0,0,0,0),den)
    for name,c in data['eq']:
        equation(row,name,int(c))
    for args in data['tests']:
        test(row,*args)
    bound=sum(abs(r) for r in row.values())
    print(len(data['tests']),'blocks,',sum(len(e[-1]) for e in data['tests']),
          'positive tests,',len(data['eq']),'equations.')
    print('Sum of absolute residuals',bound,'scale',den)
    check(bound<den,'no strict contradiction')


if __name__=='__main__':
    verify(Path(__file__).with_name('triangle.json'))
