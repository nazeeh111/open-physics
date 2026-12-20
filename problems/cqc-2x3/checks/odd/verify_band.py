"""Integer certificates for a polynomial on two qutrit observables."""
from itertools import combinations_with_replacement,product
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt
from functools import cache
import json,gzip,sys

def require(ok,msg):
    if not ok:raise ValueError(msg)

def positive(M,den,prec=72):
    """Construct an integer triangular factor whose symmetric residual is strictly diagonally dominant."""
    n=len(M);power=1<<prec
    reserve=max(1,den*power//(10**12))
    rows=[[] for _ in range(n)]
    margin=[0]*n;diag=[0]*n
    for i in range(n):
        u=rows[i]
        w=int(M[i][i])*power-sum(t*t for t in u)
        if w<reserve:raise ValueError(('bad pivot',i,w,reserve))
        p=isqrt(w-reserve)
        if p==0:raise ValueError(('null pivot',i))
        diag[i]=w-p*p
        for j in range(i+1,n):
            v=rows[j]
            q,r=divmod(int(M[i][j])*power-sum(a*b for a,b in zip(u,v)),p)
            margin[i]+=r; margin[j]+=r
            v.append(q)
        u.append(p)
    gap=min(a-b for a,b in zip(diag,margin))
    if gap<=0:raise ValueError(('residual',gap))
    return gap


I=range(9)
S=range(6)
def plus(*v):return sum(i%3 for i in v)%3+3*(sum(i//3 for i in v)%3)
def minus(i):return (-i)%3+3*(-(i//3)%3)
def flip(q):return q//3*3+(-q)%3
def weight(i):return i if i<3 else 3*(i-3)
def integer(v):
    require(int(v)==v,('nonintegral',v))
    return int(v)
def sym(a,b):
    p=[(i*a)%3+3*((i//3)*b%3)for i in I]
    s=[(i*a)%3 for i in range(3)]+[3+(i*b)%3 for i in range(3)]
    return p,s
group=[sym(a,b)for a,b in product((1,-1),repeat=2)]
@cache
def orbit(x,y):
    return min((*sorted(p[i]for i in x),*sorted(s[j]for j in y))for p,s in group)
def key(x,y):
    return orbit(tuple(sorted(x)),tuple(sorted(y)))
def charge(u):return plus(u[0],u[1],*(weight(q)for q in u[2:]))
def labels():
    rows=[[]for _ in I]
    for n in [1,2]:
        for s in combinations_with_replacement(S,n):
            for a,b in combinations_with_replacement(I,2):
                u=(a,b,*s);rows[charge(u)].append(u)
    require(all(len(r)==135 for r in rows),'row dimension')
    return rows
def trphase(u):
    # twice the real part of the normalized trace of the ordered Weyl product
    k=0;a=0;b=0
    for i in u:
        x=i%3;y=i//3
        k+=2*(a*y-b*x)
        a+=x;b+=y
    require(a%3==0 and b%3==0,'nonzero charge')
    return 2 if k%3==0 else -1
def centers(out,cs,scale):
    unique=set();t=iter(cs)
    for axis in [0,1]:
        for degree in [1,2,3]:
            for powers in combinations_with_replacement(S,degree):
                for a,b in combinations_with_replacement(I,2):
                    if charge((a,b,*powers)):continue
                    col=defaultdict(int)
                    for c in I:
                        for d in range(3*axis,3*axis+3):
                            f=weight(d);e=minus(plus(c,f))
                            col[key((a,b,c,e),(*powers,d))]+=trphase([c,e,f])
                    u=tuple(sorted((k,v)for k,v in col.items()if v))
                    if u in unique:continue
                    unique.add(u)
                    val=next(t)
                    require(type(val)==int,'nonintegral center coefficient')
                    for k,v in u:out[k]-=val*v*scale//2
    require(next(t,None)==None and len(unique)==len(cs)==362,'center count')
def consume(out,basis,gram,n,den):
    m=len(basis)
    require(len(gram)==m and 0<m<=n,'basis size')
    H=[[0]*m for _ in range(m)]
    for i,r in enumerate(gram):
        require(len(r)==m-i and all(type(x)==int for x in r),'bad gram')
        for j,v in enumerate(r,i):
            H[i][j]=H[j][i]=v
    positive(H,den,80)
    A=[[0]*n for _ in range(n)]
    for i,r in enumerate(basis):
        for k,t in r:require(type(k)==type(t)==int and 0<=k<n,'row')
        for j,s in enumerate(basis):
            a=H[i][j]
            if a:
                for k,u in r:
                    for l,v in s:A[k][l]+=a*u*v
    return A
def base(out,Z,A,wt):
    for i,x in enumerate(Z):
        a,b=minus(x[0]),minus(x[1])
        s=tuple(flip(q)for q in x[2:])
        for j,y in enumerate(Z):
            if A[i][j]:
                out[key((a,b,*y[:2]),s+y[2:])]-=wt*A[i][j]
def local(out,rows,axis,b,A,terms):
    r=[(v,t)for t in range(3) for v in rows[b+3*t if axis else 3*b+t]if len(v)==3]
    require(len(r)==90,'local size')
    # The translate average keeps only labels with zero total charge.
    for i,((k,l,a),t) in enumerate(r):
        for j,((u,v,c),s) in enumerate(r):
            h=A[i][j]
            if h:
                for g,coef in terms[(t-s)%3]:
                    out[key((minus(k),minus(l),u,v),(flip(a),c,*g))]-=h*coef
def factor(axis,par,scale):
    x=par[axis];sc,wt,e=par[2:]
    l=-1-x-e;r=1-x+e
    C=[-l*r,(l+r)*sc,-sc**2]
    terms=[[]for i in range(3)]
    for i in range(3):
        c=integer(scale*wt*C[i])
        for s in product(range(3*axis,3*axis+3),repeat=i):
            terms[sum(s)%3].append((s,c))
    return terms
def addtrace(out,w,letter,sc):
    # tr(T^2) times the real part of a trace. First letter is T.
    n=letter.count('A')+letter.count('B')
    c=integer(w*sc**n/2)
    vals={'T':I,'A':range(3),'B':range(3,6)}
    for u in product(*(vals[s]for s in letter[1:])):
        disp=[v if k=='T' else weight(v)for k,v in zip(letter[1:],u)]
        lead=minus(plus(*disp))
        k=[v for t,v in zip(letter[1:],u)if t=='T']
        r=[v for t,v in zip(letter[1:],u)if t!='T']
        require(len(k)==1,'trace degree')
        h=c*trphase([lead,*disp])
        for i in I:out[key((i,minus(i),lead,k[0]),r)]+=h
def target(out,q,sc,den,scale):
    d=F(den*scale,2)
    terms=defaultdict(F)
    for name,x,y in [('v','A','B'),('w','B','A')]:
        for j,s in enumerate(q[name]):terms['TT'+x*(j+2)]+=s
    terms['TTAB']+=2*(q['j']+q['k'])
    for name,x,y in [('m','A','B'),('n','B','A')]:
        a,b,c,e,g=q[name]
        word=[(x,a),(y,b),(x*2,c),(y*2,e),(x+y,g/2),(y+x,g/2)]
        for t,p in word:
            for r,w in word:
                terms['TT'+t+r]-=p*w/3
                terms['T'+t+'T'+r]-=2*p*w/3
    for t,s in terms.items():
        if s:addtrace(out,s*d,t,sc)
def verify(path):
    with gzip.open(path,'rt')as f:d=json.load(f,parse_float=F)
    den=d['den'];require(type(den)==int and den>0,'den')
    sc=d['sc'];par=d['par'];q=d['target']
    require(par==[F(2,5),F(2,5),F(11,20),F(1,5),F(2,25)],'wrong spectral data')
    row=[F(k,10**7)for k in (-1973405,9289848,-1584342,451500,-1124821)]
    values=[F(k,10**7)for k in (11003313,1821600,171900)]
    require(q==dict(x=F(12,25),z=F(12,25),c=F(79,100),m=row,n=row,v=values,w=values,
                    j=F(257723,10**7),k=F(257723,10**7)),'wrong target')
    require(sc==par[2]and sc>0 and par[3]>0,'scale')
    scale=12*10**6
    rows=labels()
    out=defaultdict(int)
    target(out,q,sc,den,scale)
    centers(out,d['center'],scale)
    forms=d['forms'];require(len(forms)==10,'block count')
    for i,(w,m) in enumerate([(0,1),(1,2),(3,2),(4,4)]):
        base(out,rows[w],consume(out,*forms[i],135,den),m*scale)
    for i in range(6):
        axis=i//3
        local(out,rows,axis,i%3,consume(out,*forms[i+4],90,den),factor(axis,par,scale))
    bad=[(k,v)for k,v in out.items()if v]
    print(path,'products',len(out),'discrepancies',len(bad),'positive matrices',len(forms),flush=True)
    require(not bad,bad[:5])
    return q,par
if __name__=='__main__':
    require(len(sys.argv)==1,'use without arguments')
    verify('exa41.json.gz')
