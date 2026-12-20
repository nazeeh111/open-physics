"""Verify that no conditional row vanishes under a five-site parity.
The marked labels put slot zero in the lowest bit. Spectator labels do too.
"""
from collections import Counter
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement as cr, product, permutations
from math import factorial, prod, lcm
from pathlib import Path
from operator import xor, or_
import json
from axisfour import check, logical, permute, primitive, sign

I=(0,1,2)
P=(1,0,2)
R=(2,1,0)
H=(0,2,1)
C=(1,2,0)
J=(2,0,1)
LOCAL=((),(0,1),(0,2),(1,2),I)
PAIR=list(cr(range(5),2))
NORMS=(8,24,24,24,48)


def forms():
    return [(0,(),{I:1}), (1,(),{P:1}), (1,(),{I:8,P:-3,R:-3,C:1,J:1}),
            (0,(2,),{I:1}), (1,(2,),{P:1}), (1,(2,),{I:3,P:-1}),
            (1,(0,),{I:1}), (0,(1,2),{I:1}), (1,(1,2),{I:1}),
            (1,(0,2),{I:1}), (0,I,{I:1}), (1,I,{I:1})]


def local_matrices():
    A=[[[int(x==y) for y in range(8)] for x in range(8)]]
    for g in (P,R,H):
        A.append([[int(x==y)-2*int(x==permute(g,y)) for y in range(8)] for x in range(8)])
    A.append([[sum(A[1][i][m]*A[2][m][j] for m in range(8))+A[3][i][j]
               for j in range(8)] for i in range(8)])
    for i,j in product(range(5),repeat=2):
        check(sum(A[i][x][y]*A[j][x][y] for x,y in product(range(8),repeat=2))==
              NORMS[i]*int(i==j),'local Gram')
    return A


B=local_matrices()


@cache
def right(g):
    # Return 64 times the matrix of right multiplication on both spectators.
    T=[[sum(B[i][x][y]*B[j][x][permute(g,y)] for x,y in product(range(8),repeat=2))
        for j in range(5)] for i in range(5)]
    U=[[8*t//NORMS[i] for t in row] for i,row in enumerate(T)]
    for j,x,y in product(range(5),range(8),range(8)):
        check(sum(U[i][j]*B[i][x][y] for i in range(5))==8*B[j][x][permute(g,y)],
              'local right matrix')
    return [[U[a][i]*U[b][j]+(i!=j)*U[a][j]*U[b][i] for i,j in PAIR] for a,b in PAIR]


def words():
    symbols=[16*x+y for x,y in product(range(8),repeat=2) if x.bit_count()==y.bit_count()]
    for v in cr(symbols,4):
        q=reduce(xor,v)
        if q>=v[-1] and q in symbols:
            yield bytes(v+(q,))


@cache
def wordmap(g,h,transpose=False):
    def apply(t):
        x,y=permute(g,t//16),permute(h,t%16)
        return 16*y+x if transpose else 16*x+y
    return bytes(apply(t) for t in range(256))


def coordinates():
    data={}
    reps=[]
    moves=[]
    for g,v in product(permutations(I),range(2)):
        inv=tuple(g.index(j) for j in I)
        labels=[]
        for basis in LOCAL:
            t=tuple(inv[i] for i in basis)
            k=LOCAL.index(tuple(sorted(t)))
            labels.append((k,(-1)**v*sign(t) if len(t)==3 else 1))
        acts=[(PAIR.index(tuple(sorted([labels[i][0],labels[j][0]]))),labels[i][1]*labels[j][1])
              for i,j in PAIR]
        moves.append((wordmap(g,g,v),acts))
    for w in words():
        if (w,0) in data:
            continue
        if reduce(or_,w)!=119:
            for a in range(15):
                data[w,a]=0
            continue
        alt=[(bytes(sorted(w.translate(M))),A) for M,A in moves]
        for a,(i,j) in enumerate(PAIR):
            if (w,a) in data:
                continue
            orbit={(v,*A[a]) for v,A in alt}
            check((w,a)==min((v,z) for v,z,b in orbit),'orbit order')
            if (w,a,-1) in orbit:
                label=0
            else:
                m=len(orbit)*120//prod(factorial(n) for n in Counter(w).values())
                t=64*m if a==0 and all(x%17==0 for x in w) else 0
                n=m*NORMS[i]*NORMS[j]*(1+(i!=j))
                reps.append((w,a,n,t))
                label=len(reps)
            for v,r,b in orbit:
                data[v,r]=label*b
    check(len(data)==1362*15 and len(reps)==1462,'coordinate count')
    return data,reps


def add(row,label,value):
    if label>0:
        row[label-1]+=value
    if label<0:
        row[-label-1]-=value


def low():
    keep,change=[],[]
    for a,b in product(range(4),repeat=2):
        d=a.bit_count()-b.bit_count()
        if d==0:
            keep.append(16*a+b)
        if abs(d)==1:
            change.append((16*a+b,64 if d<0 else 4))
    for h in (0,2):
        n=5-h
        for head,tail in product(cr(keep,n),cr(change,h)):
            if reduce(xor,head+tuple(t for t,y in tail)):
                continue
            parity=sum(y==64 for t,y in tail)%2
            last=tuple(t+y for t,y in tail)
            vals=[]
            for j in range(1<<n):
                if j.bit_count()%2==parity:
                    w=tuple(t+68*((j>>i)&1) for i,t in enumerate(head))+last
                    vals.append((j,bytes(sorted(w))))
            for size in range(3-h):
                for u in combinations(range(n),size):
                    mask=sum(1<<j for j in u)
                    yield h+size,[(w,(-1)**((mask&t).bit_count())) for t,w in vals]


def weight(a,b):
    i,j=PAIR[a]
    return int(b in LOCAL[i])+int(b in LOCAL[j])


def factor(a,ids):
    return (-3)**sum(weight(a,b)>0 for b in ids)


def equations(data):
    swap=wordmap(I,H)
    U=right(H)
    laws=set()
    for d,terms in low():
        L=[(w,bytes(sorted(w.translate(swap))),x) for w,x in terms]
        for a in range(15):
            if d+weight(a,2)>2:
                continue
            row=Counter()
            for w,y,b in L:
                add(row,data[w,a],-64*b)
                for j,t in enumerate(U[a]):
                    if t:
                        add(row,data[y,j],3*b*t)
            laws.add(primitive(row))
    for w in words():
        if all((x&102) in (0,102) for x in w):
            for a in range(15):
                row=Counter()
                for j,t in enumerate(U[a]):
                    add(row,data[w,j],(64*(j==a)-t)*factor(j,(1,2)))
                laws.add(primitive(row))
    laws.discard(())
    return sorted(laws,key=lambda v:(len(v),v))


def spectators(tag,k):
    E=[{0:1}]
    F=[{1:1,2:-1},{1:1,2:1,4:-2}]
    def matrix(a):
        V=(E,F)[a]
        return [[(-1)**int(k and 0 in LOCAL[i])*
                 sum(t*u*B[i][x][y] for x,t in p.items() for y,u in q.items())
                 for i in range(5)] for p in V for q in V]
    i,j=tag
    d=1+i
    e=1+j
    X,Y=matrix(i),matrix(j)
    return [[X[a*d+c][p]*Y[b*e+f][q]+(p!=q)*X[a*d+c][q]*Y[b*e+f][p]
             for p,q in PAIR] for a,b,c,f in product(range(d),range(e),range(d),range(e))]


@cache
def local_table(i,tag):
    k,ids,G=forms()[i]
    return [(wordmap(I,g),
             [[v*sum(t*factor(a,ids)*right(g)[a][b] for a,t in enumerate(x))
               for b in range(15)] for x in spectators(tag,k)]) for g,v in G.items()]


@cache
def block(i,charge):
    k,ids,_=forms()[i]
    mask=sum(1<<j for j in ids)
    r=k&~mask
    check(len(charge)==5,'charge size')
    choices=[[x for x in range(8) if ((x^r).bit_count(),x&mask)==t] for t in charge]
    L=[t for t in product(*choices) if not reduce(xor,t)]
    pairs=[]
    for x,y in product(L,repeat=2):
        u=[(a^b)&r for a,b in zip(x,y)]
        pairs.append(bytes(16*(a^t)+(b^t) for a,b,t in zip(x,y,u)))
    return len(L),pairs


def positive(data,i,charge,tag,tests,row):
    check(type(i) is int and 0<=i<len(forms()) and tag in ((0,0),(0,1),(1,1)),
          'test type')
    n,pairs=block(i,charge)
    d=(1+tag[0])*(1+tag[1])
    check(n and tests and all(len(z)==n*d and all(type(x) is int for x in z) for z in tests),
          'integer vector')
    cols=list(zip(*tests))
    loc=local_table(i,tag)
    for a in range(n):
        for b in range(a+1):
            v=[sum(x*y for x,y in zip(cols[a*d+c],cols[b*d+e]))*(1+(a!=b))
               for c,e in product(range(d),repeat=2)]
            if not any(v):
                continue
            for m,h in loc:
                w=bytes(sorted(pairs[a*n+b].translate(m)))
                for j,z in enumerate(zip(*h)):
                    if data[w,j]:
                        add(row,data[w,j],sum(x*y for x,y in zip(v,z)))


def tests(data,items):
    out=Counter()
    for i,charge,tag,vec in items:
        positive(data,i,tuple(map(tuple,charge)),tuple(tag),vec,out)
    return out


def verify(info,record=None):
    ranks=[]
    for k,ids,G in forms():
        check(all(g[x]==x for g in G for x in ids),'residual permutation')
        ranks.append(logical(k,[(g+(3,),v) for g,v in G.items()])//3)
    print('Logical ranks with three slots',ranks,flush=True)
    data,reps=coordinates()
    eq=equations(data)
    print('Coordinates',len(reps),'equations',len(eq),flush=True)
    check(len(eq)==1183,'equation count')
    y=tests(data,info['tests'])
    for z,r in zip(info['coeff'],eq,strict=True):
        check(type(z) is int,'equation coefficient')
        for j,t in r:
            y[j]+=z*t
    L=info['negative']
    check(type(L) is int and L>0,'negative target')
    D=lcm(*(n for w,a,n,t in reps))
    R=sum((y[j]+t*L)**2*(D//n) for j,(w,a,n,t) in enumerate(reps))
    if record is not None:
        for j,(w,a,n,t) in enumerate(reps):
            record(w,a,y[j]+t*L,n)
    print('Blocks',len(info['tests']),'vectors',sum(len(z[3]) for z in info['tests']))
    print('Target',L,'numerator',R,'denominator',D)
    check(R<27*L*L*D,'five-site sign')
    return R


if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('rowfull.json').read_text()))
