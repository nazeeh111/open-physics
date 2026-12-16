"""Spin-reversed pairings on every two-dimensional logical subspace.

The calculation uses unnormalized integer Pauli coefficients and the
two projectors of ranks two and one, each divided by its own trace.
"""
from collections import Counter
from functools import cache
from itertools import permutations,product
import json
from math import comb,gcd
from pathlib import Path

from cubic import parity
from pair import translate
from stars import coefficient,contract,words
from three import I,P,R,check,pair_word,tag,times


NS=(1,6)
COLORS=tuple(product(range(2),repeat=3))
ZERO=(0,0,0)
UNIT=((0,),(0,)*6)


@cache
def label(c,groups):
    t=tuple(w.count(4) for w in groups)
    if sum(t)%2:
        return None
    # Type 3-i is the matching pair omitting slot i.
    return (t,tuple(sorted((a,*(w.count(3-i) for w in groups))
                           for i,a in enumerate(c))))


def allowed(k,pure):
    if k is None:
        return False
    if not pure:
        return True
    t,u=k
    return all(sum(t)+sum(sum(z[1:]) for j,z in enumerate(u) if j!=i)
               not in (1,2) for i in range(3))


def digits(s,n,b):
    check(type(s) is str and len(s)==n and all(z in '01234'[:b] for z in s),
          'invalid label')
    return tuple(map(int,s))


@cache
def left(g):
    # Directly decompose 4 P_g L_j in the five orthogonal local matrices.
    m=[Counter() for _ in range(5)]
    for x,p,q in product(range(8),range(4),range(4)):
        y,v=pair_word(p,q,x)
        m[tag(p,q)][y,x]+=v
    def perm(y):
        return sum(((y>>(2-a))&1)<<(2-i) for i,a in enumerate(g))
    n=[{(perm(y),x):4*v for (y,x),v in z.items()} for z in m]
    L=[]
    for a in m:
        norm=sum(v*v for v in a.values())
        row=[]
        for b in n:
            dot=sum(v*b.get(t,0) for t,v in a.items())
            check(dot%norm==0,'local permutation')
            row.append(dot//norm)
        L.append(row)
    for j,x,y in product(range(5),range(8),range(8)):
        check(sum(L[i][j]*m[i][y,x] for i in range(5))==n[j].get((y,x),0),
              'permutation expansion')
    return L


@cache
def factor(g,w):
    q={():1}
    for j in w:
        q=times(q,{(i,):a for i,a in enumerate(left(g)[j]) if a})
    return q


def equation(out,name,amount,pure):
    kind,cols,code,div=name
    c=digits(cols,3,2)
    w=digits(code,7,5)
    x=sum(i in (1,2,4) for i in w)
    v=(w[:1],w[1:])
    h=Counter()
    k=label(c,v)
    if kind=='n':
        check(c[0]==0 and x<=2,'equal expectations')
        h[k]+=1
        h[label((1,)+c[1:],v)]-=1
    elif kind=='t':
        check(c==ZERO,'alternating rank')
        for g in permutations(range(3)):
            for (a,u),(b,z) in product(*(factor(g,t).items() for t in v)):
                h[label(c,(a,b))]+=parity(g)*u*z
    else:
        check((kind=='e' and (x<=2 or c[:2]==(1,1))) or
              (kind=='s' and x==0 and pure),'invalid Fourier row')
        d=1
        if kind=='e' and c[0]==c[1]:
            d=2-c[0]
            h[k]-=128
        for (a,u),(b,z) in product(*(translate(t).items() for t in v)):
            sign=(-1)**sum(i in (1,3,4) for i in a+b) if kind=='s' else 1
            h[label(c,(a,b))]+=sign*d*u*z
    r={t:a for t,a in h.items() if a and allowed(t,pure)}
    check(r and div==gcd(*r.values()),'row divisor')
    for t,a in r.items():
        out[t]+=amount*(a//div)


def scalar(out,lab,amount):
    t,cols,i,j=lab
    a,b=digits(cols,2,2)
    check(i in range(2) and j in range(7) and
          (t in ('A','D','S') if a==b else t in ('B','S')),'scalar test')
    for u,v in product(range(2),range(7)):
        k=label((a,b,0),((1,)*u+(0,)*(1-u),(1,)*v+(0,)*(6-v)))
        direct=int((u,v)==(i,j))
        K=coefficient(1,i,u)*coefficient(6,j,v)
        s={'A':direct,'D':(2-a)*K-128*direct,'B':K,'S':(-1)**(u+v)*K}[t]
        out[k]+=amount*comb(6,v)*3**(u+v)*s


def positive(out,lab,z,amount):
    check(amount>0 and all(type(x) is int for x in z),'test multiplier or vector')
    if lab[0] in ('A','B','S','D'):
        check(z==[1],'scalar scale')
        scalar(out,lab,amount)
        return
    name,cols,r,k,s,l=lab
    check(0<=2*k<=r<=1 and 0<=2*l<=s<=6,'site counts')
    h=r+1
    w=s-2*l+1
    def apply(c,g,flip,t=1,row=0,col=0):
        z2=[z[(h*row+i)*w+u]*z[(h*col+j)*w+v]
            for i,j,u,v in product(range(h),range(h),range(w),range(w))]
        contract(NS,((r,k),(s,l)),g,flip,z2,t*amount,out,lambda x:label(c,x))
    if name=='cup':
        last=digits(cols,1,2)[0]
        check(len(z)==2*h*w,'stacked vector length')
        for i,j in product(range(2),repeat=2):
            apply((i,j,last),P,True,row=j,col=i)
        return
    c=digits(cols,3,2)
    check(name in ('m','q') and len(z)==h*w,'unstacked test')
    if name=='m':
        apply(c,I,False)
    elif c==ZERO:
        for t,g in [(3,I),(-2,P),(-2,R),(1,(1,2,0)),(1,(2,0,1))]:
            apply(c,g,True,t)
    elif c[0] in c[1:]:
        apply(c,I,True,2-c[0])
        apply(c,P if c[0]==c[1] else R,True,-1)
    else:
        apply(c,I,True)


def verify(data,pure,num,den):
    check(tuple(data['split'])==NS and data['pure'] is pure,'hypotheses')
    D=int(data['den'])
    check(D>0 and D%64==0,'scale')
    row=Counter()
    scalar(row,('S','00',1,1),-D//64)
    for lab,z,k in data['tests']:
        positive(row,lab,z,int(k))
    for name,k in data['eq']:
        equation(row,name,int(k),pure)
    keys={label(c,(a,b)) for c,a,b in product(COLORS,words(1),words(6))}
    check(set(row)<=keys,'coordinates')
    active={k for k in keys if allowed(k,pure)}
    one=label(ZERO,UNIT)
    rest=sum(abs(row[k]) for k in active-{one})
    lower=-row[one]-rest
    print('Logical plane,','pure' if pure else 'general',len(active),'variables,',
          len(data['tests']),'tests,',len(data['eq']),'equations. Lower',lower,'/',D,
          flush=True)
    check(lower*den>num*D,'logical plane bound')


if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('plane.json').read_text()),False,15528,1000000)
    verify(json.loads(Path(__file__).with_name('planepure.json').read_text()),True,57726,1000000)
