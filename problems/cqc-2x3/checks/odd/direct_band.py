"""Independent direct evaluations of the quartic polynomial identity.
Run with python3 -B direct_band.py.
Exact arithmetic in Q[omega], omega^2 + omega + 1 = 0.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations_with_replacement as comb
import gzip,json

with gzip.open(Path(__file__).resolve().parent/'exa41.json.gz') as reader:
    cert=json.load(reader, parse_float=F)
assert cert['sc']==F(11,20)
assert cert['par']==[F(2,5),F(2,5),F(11,20),F(1,5),F(2,25)]
w=list(map(F,['-.1973405','.9289848','-.1584342','.04515','-.1124821']))
v=list(map(F,['1.1003313','.18216','.01719']))
j=F('.0257723')
q=cert['target']
assert q['m']==q['n']==w and q['v']==q['w']==v and q['j']==q['k']==j

R=range(3)
omega=[(1,0),(0,1),(-1,-1)]
def times(x,y):
    a,b=x
    c,d=y
    return (a*c-b*d,a*d+b*c-b*d)
def timesreal(x,d):
    return (x[0]*d,x[1]*d)
def conjugate(x):
    a,b=x
    return (a-b,-b)
def total(entries):
    a=b=0
    for c,d in entries:
        a+=c
        b+=d
    return (a,b)
def mat(op):
    return [[op(r,s) for s in R] for r in R]
def mm(X,Y):
    return mat(lambda r,s:total(times(X[r][t],Y[t][s]) for t in R))
def mix(*pairs):
    return mat(lambda r,s:total(timesreal(X[r][s],k) for k,X in pairs))
def adj(X):
    return mat(lambda r,s:conjugate(X[s][r]))
def tr(X):
    a,b=total(X[r][r] for r in R)
    assert b==0
    return a
def trn(X):
    return F(tr(X),3)
def wd(a,b):
    return mat(lambda r,s:omega[(a*b+b*r)%3] if r==(s+a)%3 else (0,0))
W=[wd(a,b) for a in R for b in R]
I=W[0]
def modes(X):
    result=[]
    for U in W:
        a,b=total(times(conjugate(U[r][s]),X[r][s]) for r in R for s in R)
        assert a%3==b%3==0
        result.append((a//3,b//3))
    return result
def changed(X,parity,anti):
    return mat(lambda r,s:(conjugate if anti else lambda z:z)(X[(r*parity)%3][(s*parity)%3]))
def translated(X,U):
    return mm(mm(U,X),adj(U))
def V(X):
    sq=mm(X,X)
    return mix((v[0],sq),(v[1],mm(sq,X)),(v[2],mm(sq,sq)))
def direct(T,X,Y,D):
    A=mix((F(11,20*D),X))
    B=mix((F(11,20*D),Y))
    C=mix((F(1,2),mm(A,B)),(F(1,2),mm(B,A)))
    T2=mm(T,T)
    assert tr(mm(T2,A))==tr(mm(T2,B))==0
    def gamma(A,B):
        L=mix(*zip(w,[A,B,mm(A,A),mm(B,B),C]))
        TL=mm(T,L)
        return (trn(mm(T2,mm(L,L)))+2*trn(mm(TL,TL)))/3
    return trn(T2)*(trn(mm(T2,mix((1,V(A)),(1,V(B)),(4*j,C))))-gamma(A,B)-gamma(B,A))/2

# Derive row labels by adding shift and clock exponents directly.
rows={(a,b):[] for a in R for b in R}
for degree in (1,2):
    for u in comb(range(6),degree):
        for k,h in comb(range(9),2):
            phase=(k%3+h%3+sum(i for i in u if i<3))%3
            shift=(k//3+h//3+sum(i-3 for i in u if i>=3))%3
            rows[shift,phase].append((k,h,u))
def gram(idx,data,T,x,y,D):
    # Monomials carry a common denominator D^2, including linear score rows.
    cs=modes(T)
    score=modes(x)[:3]+modes(y)[::3]
    terms=[]
    for k,h,u in data:
        a=times(cs[k],cs[h])
        a=times(a,score[u[0]])
        terms.append(times(a,score[u[1]]) if len(u)==2 else timesreal(a,D))
    basis,H=cert['forms'][idx]
    z=[total(timesreal(terms[i],k) for i,k in r) for r in basis]
    acc=0
    for i,((a,b),part) in enumerate(zip(z,H,strict=True)):
        acc+=part[0]*(a*a-a*b+b*b)
        for u,(c,d) in zip(part[1:],z[i+1:],strict=True):
            acc+=u*((2*a-b)*c+(2*b-a)*d)
    assert acc>=0
    return F(acc,cert['den']*D**4)
def grams(T,X,Y,D):
    value=0
    for i,(pair,mul) in enumerate([((0,0),1),((0,1),2),((1,0),2),((1,1),4)]):
        value+=mul*gram(i,rows[pair],T,X,Y,D)
    # Translate actual operators by shifts or clocks before evaluating local terms.
    for typ in [0,1]:
        for direction in R:
            U=wd(0,direction) if typ else wd(direction,0)
            P,A,B=[translated(M,U) for M in (T,X,Y)]
            if typ:
                lam,im=total(B[0])
            else:
                lam,im=A[0][0]
            assert im==0
            lam=F(11*lam,20*D)
            factor=F(1,5)*(lam+F(148,100))*(F(68,100)-lam)
            assert factor>=0
            for k in R:
                words=[row for h in R for row in rows[(h,k) if typ else (k,h)] if len(row[2])==1]
                value+=factor*gram(4+3*typ+k,words,P,A,B,D)/3
    return value
def run(title,T):
    # Center exactly before independent physical and Gram evaluations.
    raw=mm(T,T)
    tr0=tr(raw)
    def center(X):
        return mix((3*tr0,X),(-3*tr(mm(raw,X)),I))
    X=center(mat(lambda r,s:([5,-3,1][r],0) if r==s else (0,0)))
    Y=center(mat(lambda r,s:[(0,0),(2,-3),(5,3)][(r-s)%3]))
    D=3*tr0*16
    T=mix((3,T))
    assert all(M==adj(M) for M in [T,X,Y])
    target=direct(T,X,Y,D)
    evaluated=[]
    for p in [-1,1]:
        for anti in [False,True]:
            triple=[changed(M,p,anti) for M in [T,X,Y]]
            assert direct(*triple,D)==target
            evaluated.append(grams(*triple,D))
    observed=sum(evaluated)/4
    print(title,'target',target,'difference',observed-target,'unaveraged differences',sum(a!=target for a in evaluated),flush=True)
    assert observed==target

run('complex', [[(17,0),(2,3),(-4,1)],[(-1,-3),(19,0),(1,-2)],[(-5,-1),(3,2),(15,0)]])
run('absent R column', [[(0,0),(0,0),(0,0)],[(0,0),(7,0),(1,-2)],[(0,0),(3,2),(9,0)]])
L=10**12
run('tiny R column', [[(1,0),(0,0),(0,0)],[(0,0),(7*L,0),(L,-2*L)],[(0,0),(3*L,2*L),(9*L,0)]])
run('rank one, two absent Q columns',mat(lambda r,s:omega[(r-s)%3]))
