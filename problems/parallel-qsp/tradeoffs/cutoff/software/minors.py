"""Test weighted Cauchy selection via explicit Cauchy determinants and residue products."""
from fractions import Fraction as Q
from dataclasses import dataclass
from itertools import combinations
from math import prod,isqrt
from collections import Counter

@dataclass(frozen=True)
class G:
    x:Q
    y:Q=0
    def __add__(self,z):
        z=conv(z)
        return G(self.x+z.x,self.y+z.y)
    __radd__=__add__
    def __neg__(self): return G(-self.x,-self.y)
    def __sub__(self,z): return self+(-conv(z))
    def __rsub__(self,z): return conv(z)-self
    def __mul__(self,z):
        z=conv(z)
        return G(self.x*z.x-self.y*z.y,self.x*z.y+self.y*z.x)
    __rmul__=__mul__
    def __truediv__(self,z):
        z=conv(z)
        p=self*G(z.x,-z.y)
        d=squared(z)
        return G(Q(p.x,d),Q(p.y,d))
    def __rtruediv__(self,z): return conv(z)/self

def conv(z): return z if isinstance(z,G) else G(Q(z))
def squared(z):
    z=conv(z)
    return z.x*z.x+z.y*z.y
def c(x,y=0): return G(Q(x),Q(y))
def check(ok,detail):
    if not ok: raise ArithmeticError(detail)

scale=1<<320
events=Counter()

def allowance(value,T):
    d=squared(1-value)
    k=isqrt((d.numerator*scale**2)//d.denominator)
    lo=Q(k,scale)+Q(1,T)
    hi=lo if k*k*d.denominator==d.numerator*scale**2 else lo+Q(1,scale)
    return lo*lo,hi*hi

def find(poles,points,T,name):
    # q=-1. All input poles have nonnegative real part.
    q=c(-1)
    b={}
    dual=conv(1)
    for w,weight in poles:
        if w!=conv(0): b[w]=weight*w/(w-q)
        dual+=weight*q/(q-w)
    check(dual.y==0,'conjugate symmetry')
    b[q]=conv(1)
    v={w:(dual if w==q else conv(1)) for w in b}
    def field(z):
        f=1+z/(z-q)*(sum(weight/(z-w) for w,weight in poles)-1)
        check(f==sum(v[w]*b[w]/(z-w) for w in b),'partial fractions')
        return f
    allowed={z:allowance(field(z),T) for z in points}
    V=sum(abs(v[w].x) for w in v)
    # A minor with duplicated rows vanishes. Keep one representative.
    rows=list(dict.fromkeys(points))
    cols=list(b)
    distances={(z,w):squared(z-w) for z in rows for w in cols}
    values=[]
    for k in range(0,min(len(rows),len(cols))+1):
        for J in combinations(rows,k):
            numer=prod(squared(x-y) for x,y in combinations(J,2))
            A=prod(allowed[x][0] for x in J)
            B=prod(allowed[x][1] for x in J)
            for I in combinations(cols,k):
                d=numer*prod(squared(x-y) for x,y in combinations(I,2))*prod(squared(b[w]) for w in I)
                d=Q(d,prod(distances[x,w] for x in J for w in I))
                values.append((d/B,d/A,J,I))
    win=max(values,key=lambda entry:entry[0])
    lo,hi,J,I=win
    # The selected lower bound must dominate all other upper bounds.
    check(all(row==win or row[1]<=lo for row in values),(name,'interval overlap'))
    k=len(J)
    events['matrices']+=1
    events['minors']+=len(values)
    events['synthetic included']+=q in I
    events['conjugate pairs included']+=sum(w.y>0 and G(w.x,-w.y) in I for w in I)
    events['unequal weights']+=len({e for e in allowed.values()})>=2
    events['strict subrank']+=k<min(len(rows),len(cols))
    events['duplicate candidates']+=len(points)-len(rows)
    def R(z):
        return prod((z-t for t in J),start=conv(1))/prod((z-w for w in I),start=conv(1))
    residues={}
    for w in I:
        res=prod((w-z for z in J),start=conv(1))/prod((w-vv for vv in I if vv!=w),start=conv(1))
        check(squared(res/b[w])<=(V+k)**2,(name,'residue'))
        residues[w]=res
        events['residues']+=1
    for z in rows:
        check(squared(R(z))<=(1+k+V)**2*allowed[z][0],(name,'unselected row'))
        events['residuals']+=1
    for z in rows+[c(Q(i,17),Q(-1,13)) for i in range(35)]:
        check(R(z)==conv(1)+sum(residues[w]/(z-w) for w in I),(name,'rational identity'))
        events['rational identities']+=1
    print(name,'rows',len(rows),'poles',len(cols),'minors',len(values),'order',k,'auxiliary',int(q in I),flush=True)

def run():
    find([],[],65,'empty')
    find([], [c('1.5'),c('1.9')],1025,'inactive')
    find([(c(0),Q(1,2))],[c('0.5'),c('0.5'),c('0.500000001')],2**80+1,'origin')
    for h in (20,40,80,140):
        s=Q(1,2**h)
        find([(c('0.25'),Q(1,4))],
             [c(Q(1,2)+s),c(Q(1,2)-s),c(Q(1,2),s),c('0.9')],2**(h+2)+1,'near'+str(h))
    for j in range(1,9):
        poles=[(c('0.375',Q(1,2**j)),Q(2,9)),(c('0.375',Q(-1,2**j)),Q(2,9)),
               (c('0.75'),Q(1,4)),(c(0),Q(1,8))]
        rows=[c(Q(g,64),Q(j,4096)) for g in (8,16,23,25,36,55,60)]
        find(poles,rows,2**50+1,'mixed'+str(j))
    print(dict(events))

if __name__=='__main__':run()
