"""Test a logical action by a product Pauli on three sites."""
from collections import Counter
from functools import cache
from itertools import permutations,product
import json
from math import gcd
from pathlib import Path
from parity import letters,digits,category,group,sign
from three import check,times,pair_word,I,P,R


def parse(word):
    check(len(word)==7 and all(i in '0123456789' for i in word[:3])
          and all(i in '01234' for i in word[3:]),'site pattern')
    w=tuple(map(int,word))
    return w[:3],w[3:]


def slots(c):
    check(type(c) is str and len(c)==3 and all(a in '01' for a in c),'colors')
    return tuple(map(int,c))


@cache
def translate(c,u,v):
    left=tuple(letters[1][i] for i in u)
    right=tuple(letters[0][i] for i in v)
    if sum(all(t) for t in left+right)%2:
        return None,0
    for j in range(3):
        if sum(t[j]==1 for t in left)%2:
            return None,0
        w=sum(t[j]!=0 for t in right)
        if w+max(sum(t[j]!=0 for t in left),sum(t[j]!=2 for t in left))<=2:
            return None,0
    def move(a,g):
        return tuple(sorted(tuple(t[i] for i in g) for t in a))
    best=None
    coeff=0
    for a,b in [(0,1),(0,2),(1,2),(3,3)]:
        marks=tuple(tuple((2-z if z!=1 and j in (a,b) else z)
                           for j,z in enumerate(t)) for t in left)
        h=(-1)**(c[a]+c[b]) if a!=3 else 1
        for g in permutations(range(3)):
            k=tuple(c[i] for i in g),move(marks,g),move(right,g)
            if best is None or k<best:
                best=k
                coeff=h
            elif k==best and coeff!=h:
                coeff=0
    return (best,coeff) if coeff else (None,0)


def put(row,c,u,v,m):
    k,a=translate(c,u,v)
    if a:
        row[k]+=a*m


@cache
def local(k):
    L=[Counter() for _ in letters[k]]
    for x,a,b in product(range(8),range(4),range(4)):
        y,v=pair_word(a,b,x)
        L[digits[k][category(a,b,k)]][y,x]+=v
    return L


@cache
def permute(k,g,f):
    # Expand f L_j P_g by taking inner products of the local matrices.
    def shift(x):
        return sum(((x>>(2-j))&1)<<(2-i) for i,j in enumerate(g))
    L=local(k)
    S=[{(y,x):f*z[y,shift(x)] for x,y in product(range(8),repeat=2)}
       for z in L]
    M=[]
    for a in L:
        norm=sum(t*t for t in a.values())
        r=[]
        for b in S:
            h=sum(t*b[key] for key,t in a.items())
            check(h%norm==0,'nonintegral local transform')
            r.append(h//norm)
        M.append(r)
    for j,t in enumerate(S):
        for coord,v in t.items():
            check(sum(L[i][coord]*M[i][j] for i in range(len(L)))==v,
                  'matrix unit expansion')
    return M


@cache
def change(k,g,f,w):
    Y=permute(k,g,f)
    row={():1}
    for j in w:
        row=times(row,{(i,):x for i,x in enumerate(Y[j]) if x})
    return row


def equation(row,lab,amount):
    kind,colors,word,d=lab
    c=slots(colors)
    u,v=parse(word)
    wt=sum(letters[1][i][0]!=0 for i in u)+sum(letters[0][i][0]!=0 for i in v)
    h=Counter()
    def add(g,f,m):
        for (x,b),(y,t) in product(change(1,g,f,u).items(),change(0,g,f,v).items()):
            put(h,c,x,y,b*t*m)
    if kind=='n':
        check(wt<=2 and c[0]==0,'common low coefficient')
        put(h,c,u,v,1)
        put(h,(1,)+c[1:],u,v,-1)
    elif kind=='e':
        check(wt<=2 or c[:2]==(1,1),'swap test')
        if c[0]==c[1]:
            add(P,2,2-c[0])
            put(h,c,u,v,-128)
        else:
            add(P,2,1)
    elif kind=='t':
        check(c==(0,0,0),'wedge rank')
        for g in permutations(range(3)):
            add(g,4,sign(g))
    else:
        raise ValueError('unknown equation')
    check(d>0 and d==gcd(*h.values()),'row divisor')
    for k,z in h.items():
        row[k]+=amount*(z//d)


def power(row,lab,z,amount):
    check(amount>0 and all(type(t) is int for t in z),'positive form')
    kind,col=lab[:2]
    if kind=='sq':
        c=slots(col)
        u,v=parse(lab[2])
        check(len(lab)==3 and z==[1] and c[0]==c[1] and
              all(letters[1][j][2]==0 for j in u) and
              all(letters[0][j][2]==0 for j in v),'square')
        put(row,c,u,v,amount)
        return
    check(kind in ('m','q','cup') and len(lab)==7,'form label')
    def add(c,g,flip,t=1,rowindex=0,colindex=0):
        m,A=group(1,g,flip,tuple(lab[2:5]),3)
        n,B=group(0,g,flip,tuple(lab[5:]),4)
        check(len(z)==(2 if kind=='cup' else 1)*m*n,'vector length')
        for (h,j),p in B.items():
            r=Counter()
            for (a,b),q in A.items():
                w=z[(rowindex*m+a)*n+h]*z[(colindex*m+b)*n+j]
                if w:
                    for i,v in q.items():
                        r[i]+=w*v
            for x,u in r.items():
                if u:
                    for y,v in p.items():
                        put(row,c,x,y,u*v*t*amount)
    if kind=='cup':
        check(col in ('0','1'),'cup label')
        for a,b in product(range(2),repeat=2):
            add((a,b,int(col)),P,True,rowindex=b,colindex=a)
        return
    c=slots(col)
    if kind=='m':
        add(c,I,False)
    elif c==(0,0,0):
        for t,g in [(3,I),(-2,P),(-2,R),(1,(1,2,0)),(1,(2,0,1))]:
            add(c,g,True,t)
    elif c[0] in c[1:]:
        add(c,I,True,2-c[0])
        add(c,P if c[0]==c[1] else R,True,-1)
    else:
        add(c,I,True)


def verify(data):
    row=Counter()
    for lab,c in data['eq']:
        equation(row,lab,int(c))
    for lab,z,c in data['tests']:
        power(row,lab,z,int(c))
    k,a=translate((0,0,0),(0,)*3,(0,)*4)
    check(a==1,'empty moment')
    q=row.pop(k,0)
    r=sum(abs(x) for x in row.values())
    print('Terms',len(data['tests']),'equations',len(data['eq']),'constant',q,
          'absolute remainder',r,flush=True)
    check(q+r<0,'no contradiction')
    check(len(data['tests'])==153 and len(data['eq'])==825 and
          q < -99*10**38 and r < 2*10**34,'published bounds')


if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('logical3.json').read_text()))
