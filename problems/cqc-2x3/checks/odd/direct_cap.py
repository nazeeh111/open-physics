"""Exact physical trace vs. Gram evaluation on a centered noncommuting test.
Standalone. Uses no verifier code. Integers in Z[w], w^2+w+1=0.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement as choose, product
from pathlib import Path
import gzip, json

class Z:
    def __init__(self,a,b=0):
        self.a,self.b=a,b
    def __add__(self,y):
        if isinstance(y,int): return Z(self.a+y,self.b)
        return Z(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __mul__(self,y):
        a,b=self.a,self.b
        if isinstance(y,int): return Z(a*y,b*y)
        return Z(a*y.a-b*y.b, a*y.b+b*y.a-b*y.b)
    __rmul__=__mul__
    def star(self): return Z(self.a-self.b,-self.b)
    def over3(self):
        assert self.a%3==self.b%3==0
        return Z(self.a//3,self.b//3)
    def real(self):
        assert self.b==0
        return self.a
    def norm(self): return self.a**2-self.a*self.b+self.b**2

roots=[Z(1),Z(0,1),Z(-1,-1)]
r=range(3)
def mat(f): return [[f(i,j) for j in r] for i in r]
def mm(A,B): return mat(lambda i,j:sum(A[i][k]*B[k][j] for k in r))
def comb(*pairs): return mat(lambda i,j:sum(s*M[i][j] for s,M in pairs))
def tr(A,*rest):
    for B in rest:A=mm(A,B)
    return sum(A[i][i] for i in r).over3()
def W(b,a): return mat(lambda i,j:roots[(a*b+b*i)%3]*int((i-j-a)%3==0))
def coeff(A,b,a): return tr(W(-b,-a),A)

I=W(0,0)
p,q,h=Z(1,2),Z(-2,1),Z(1,-1)
T=comb((3,[[Z(12),p,q],[p.star(),Z(9),h],[q.star(),h.star(),Z(15)]]))
U0=mat(lambda i,j:Z((-2,1,4)[i]*int(i==j)))
B0=comb((Z(1,3),W(0,1)),(Z(1,3).star(),W(0,2)))
n=tr(T,T).real()
def center(M): return comb((n,M),(-tr(T,T,M).real(),I))
Ut,Bt=center(U0),center(B0)
R=1000*n
U=comb((100,Ut))
B=Bt
assert tr(T,T,U).real()==tr(T,T,B).real()==0
print('n, B eigenvalues',n,[F(sum(coeff(B,0,a)*roots[a*j%3] for a in r).real(),R) for j in r])
# Actual U,B have denominator R. V has denominator 200*R^2.
V=comb((200*R,U),(-200*R,B),(-7,mm(U,B)),(-7,mm(B,U)))
gamma=F(tr(T,T,V,V).real()+2*tr(T,V,T,V).real(),3*n*40000*R**4)
uu=F(tr(T,T,U,U).real(),n*R**2)
bb=F(tr(T,T,B,B).real(),n*R**2)
ub=F((tr(T,T,U,B)+tr(T,T,B,U)).real(),2*n*R**2)
skew=bb-F(tr(T,B,T,B).real(),n*R**2)
eta_term=F(15,1000)*F(tr(U,U).real(),R**2)*skew
assert ub!=0 and eta_term>0
print('mixed trace and normalized trace correction',ub,eta_term)

# U/1.8 and B/.35 have the common denominator D.
D=3150*n
def rows(sb,sa):
    tc=[coeff(T,sb*b,sa*a) for a in r for b in r]
    score=[175*coeff(Ut,sb*b,0) for b in r]+[9*coeff(Bt,0,sa*a) for a in r]
    blocks={(b,a):[] for b in r for a in r}
    linear={(b,a):[] for b in r for a in r}
    for size in (1,2):
        for s in choose(range(6),size):
            if sum(i<3 for i in s)>1: continue
            b=sum(i for i in s if i<3)
            a=sum(i-3 for i in s if i>=3)
            x=score[s[0]]*(D if size==1 else score[s[1]])
            for i,j in choose(range(9),2):
                key=((b+i%3+j%3)%3,(a+i//3+j//3)%3)
                v=x*tc[i]*tc[j]
                blocks[key].append(v)
                if size==1:linear[key].append(v)
    yield [blocks[k] for k in ((0,0),(1,0),(0,1),(1,1))],[1,2,2,4],1
    for j in r:
        x=sum(score[3+a]*roots[a*j%3] for a in r).real()
        suites=[[v*roots[a*j%3] for a in r for v in linear[b,a]] for b in r]
        yield suites,[1,1,1],F(34*(35*x+200*D)*(D-35*x),3*10**6*D**2)

def quadratic(z,H):
    basis,upper=H
    y=[sum(z[k]*a for k,a in row) for row in basis]
    value=0
    for i,row in enumerate(upper):
        value+=row[0]*y[i].norm()
        for j,c in enumerate(row[1:],i+1):
            x=y[i].star()*y[j]
            value+=c*(2*x.a-x.b)
    return value

for index,d in [(0,F(1,20)),(1,0)]:
    path=Path(__file__).resolve().parent/f'exu50-{index}.json.gz'
    with gzip.open(path,'rt') as stream: data=json.load(stream)
    grams=0
    for sb,sa in product([1,-1],repeat=2):
        for m,(suites,weights,f) in enumerate(rows(sb,sa)):
            forms=data['forms'][4:] if m else data['forms'][:4]
            grams+=f*sum(w*quadratic(v,H) for v,w,H in zip(suites,weights,forms))
    grams=F(grams,4*D**4*n**2*data['den'])
    target=F(1114,1000)*uu+30*bb+2*d*ub+eta_term-gamma
    print(index,'target',target,'residual',target-grams,'wrong trace factor',target+2*eta_term-grams)
    assert grams==target
    assert grams!=target+2*eta_term and grams!=target+F(1,10)*ub
