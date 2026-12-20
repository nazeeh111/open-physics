"""Construct both density matrices over Q(sqrt(2),sqrt(3),sqrt(7),i).
Check spectral relations, Pauli moments, joint tables and local Gram data
exactly. For entropy evaluation use 70-digit decimal logarithms independent
of the power-series intervals in examples.py.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
from decimal import Decimal as D, getcontext
from pathlib import Path
if not __debug__:
    raise RuntimeError("Run without -O so all algebraic checks are active.")
getcontext().prec=70

factors=[prod(v for h,v in enumerate([2,3,7,-1]) if k>>h & 1) for k in range(16)]
class A:
    __slots__=('coef',)
    def __init__(self,v):
        if isinstance(v,dict):self.coef={i:F(x) for i,x in v.items() if x}
        elif isinstance(v,A):self.coef=v.coef
        else:self.coef={0:F(v)} if v else {}
    def __add__(self,v):
        a=self.coef.copy()
        for k,x in A(v).coef.items():a[k]=a.get(k,0)+x
        return A(a)
    __radd__=__add__
    def __neg__(self):return A({k:-x for k,x in self.coef.items()})
    def __sub__(self,v):return self+(-A(v))
    def __rsub__(self,v):return -self+A(v)
    def __mul__(self,v):
        a={}
        for k,x in self.coef.items():
            for j,y in A(v).coef.items():a[k^j]=a.get(k^j,0)+x*y*factors[k&j]
        return A(a)
    __rmul__=__mul__
    def __truediv__(self,v):return self*F(1,v)
    def __eq__(self,v):return self.coef==A(v).coef
    def __repr__(self):return str(self.coef)
    def cc(self):return A({k:(-1 if k>=8 else 1)*x for k,x in self.coef.items()})
    def real(self):
        assert all(k<8 for k in self.coef)
        return sum((D(x.numerator)*D(factors[k]).sqrt()/D(x.denominator) for k,x in self.coef.items()),D(0))

r2,r3,r7,im=[A({k:1}) for k in (1,2,4,8)]

w=(im*r3-1)/2
def mat(n,f):
    return tuple(tuple(A(f(i,j)) for j in range(n)) for i in range(n))
def eye(n):
    return mat(n,lambda i,j: int(i==j))
def zero(n):return mat(n,lambda i,j:0)
def tr(U):
    return sum(row[i] for i,row in enumerate(U))
def adj(U):
    return mat(len(U),lambda i,j:U[j][i].cc())
def mul(U,V):
    assert len(U)==len(V)
    return mat(len(U),lambda i,j:sum(U[i][k]*V[k][j] for k in range(len(U))))
def sq(U):return mul(U,U)
def kron(U,V):
    n=len(V)
    return mat(len(U)*n,lambda i,j:U[i//n][j//n]*V[i%n][j%n])
def bra(v):
    return mat(len(v),lambda i,j:v[i]*v[j].cc())
def lin(*terms):
    return mat(len(terms[0][1]),lambda i,j:sum(A(c)*U[i][j] for c,U in terms))
def diff(U,V): return lin((1,U),(-1,V))
def comm(U,V):return diff(mul(U,V),mul(V,U))
def anti(U,V):return lin((1,mul(U,V)),(1,mul(V,U)))
def det2(U):return U[0][0]*U[1][1]-U[1][0]*U[0][1]
def decimal(x):
    if isinstance(x,D):return x
    return A(x).real()
def sx(x):
    v=decimal(x)
    assert v>=0
    return -v*v.ln() if v else D(0)
def entropy(spectrum):
    return sum(sx(x) for x in spectrum)
def spectrum2(U):
    a=tr(U).real()
    b=(a*a-4*det2(U).real()).sqrt()
    return [(a+b)/2,(a-b)/2]
I2,I3=eye(2),eye(3)
X=mat(2,lambda i,j:int(i!=j))
Y=mat(2,lambda i,j:(i-j)*im)
Z=mat(2,lambda i,j:(1-2*i)*int(i==j))
Q=[bra(v) for v in I3]
R=[bra([r3*[A(1),w,w*w][i*j%3]/3 for i in range(3)]) for j in range(3)]
assert all(tr(mul(q,r))==F(1,3) for q,r in product(Q,R))
e0=I3[0]
ep=(A(0),r2/2,r2/2)
P=lin((1,Q[0]),(1,bra(ep)))
P0=diff(I3,P)
Dstar=lin((r2*r3/2,diff(Q[0],R[0])))
Ystar=mat(3,lambda i,j:im*(ep[i]*e0[j]-e0[i]*ep[j]))
assert sq(Dstar)==P and adj(Dstar)==Dstar and tr(Dstar)==0
assert sq(Ystar)==P and adj(Ystar)==Ystar and anti(Dstar,Ystar)==zero(3)
N=lin((F(3,4),Dstar),(r7/4,Ystar))
Pp=lin((F(1,2),P),(F(1,2),N))
Pm=lin((F(1,2),P),(-F(1,2),N))
for T in [Pp,Pm,P0]:
    assert adj(T)==T==sq(T) and tr(T)==1
for T,V in product([Pp,Pm,P0],repeat=2):
    if T!=V: assert mul(T,V)==zero(3)
h=r2*r3/4
s,eta=F(1,2),F(1,20)
u,v=s*(1-h)/2,s*(1+h)/2
for basis,moment in [(Q,h),(R,-h)]:
    for j,Rj in enumerate(basis):
        assert tr(mul(Rj,Ystar))==0
        for proj,sn in [(Pp,1),(Pm,-1)]:
            assert tr(mul(Rj,proj))==((1+sn*moment)/2 if j==0 else (1-sn*moment)/4)
P6=kron(I2,P)
assert comm(Pp,Ystar)!=zero(3)
K=lin((s,kron(X,Pp)),(s,kron(Z,Pm)),(eta,kron(Y,Ystar)))
B=lin((im,comm(Pp,Ystar)))
assert B==lin((im*F(3,4),mul(Dstar,Ystar)))
assert sq(B)==lin((F(9,16),P)) and tr(B)==0 and B==adj(B)
assert K==adj(K) and tr(K)==0 and mul(K,P6)==K
assert sq(K)==lin((s*s+eta*eta,P6),(s*eta,kron(lin((1,X),(1,Z)),B)))
rps=[(s*s+eta*eta+sn*r2*s*eta*F(3,4)).real().sqrt() for sn in [1,-1]]
assert 0<rps[1]<rps[0]<1
print('Exact spectral relations, Pauli commutator signs and Q/R weights established.')
def qcond(rho,Rj):
    # Qubit state weighted by the probability of a qutrit projection.
    return mat(2,lambda i,j:sum(rho[3*i+a][3*j+b]*Rj[b][a] for a,b in product(range(3),repeat=2)))
def bcond(rho,T):
    return mat(3,lambda i,j:sum(rho[3*a+i][3*b+j]*T[b][a] for a,b in product(range(2),repeat=2)))
def outcomes(T):
    return [lin((F(1,2),I2),(F(sn,2),T)) for sn in [1,-1]]
def classical_mi(conds,T):
    joint=[[tr(mul(U,V)) for V in outcomes(T)] for U in conds]
    assert all(x.real()>0 for row in joint for x in row)
    return entropy([sum(row) for row in joint])+entropy([sum(col) for col in zip(*joint)])-entropy([x for row in joint for x in row])
def gr(amps,Rj):
    return mat(2,lambda i,j:tr(mul(anti(amps[i],amps[j]),Rj))/2)
for i,t in enumerate([F(0),F(1,50)]):
    m=1-t
    rho=lin((m/4,P6),(m/4,K),(t/2,kron(I2,P0)))
    assert adj(rho)==rho and tr(rho)==1
    values=[decimal(m)*(1+sn*r)/4 for sn,r in product([1,-1],rps)]+[decimal(t)/2]*2
    assert sum(x>0 for x in values)==4+2*i
    V=eye(6)
    for power in range(1,7):
        V=mul(V,rho)
        assert abs(tr(V).real()-sum(x**power for x in values))<D('1e-64')
    Astate,Bstate=qcond(rho,I3),bcond(rho,I2)
    x=m*s/2
    assert tr(Astate)==1 and tr(mul(Astate,Y))==0
    assert tr(mul(Astate,X))==tr(mul(Astate,Z))==x
    assert Bstate==lin((m/2,P),(t,P0))
    IAB=entropy(spectrum2(Astate))+entropy([m/2,m/2,t])-entropy(values)
    c=m/(1+t)
    observations={}
    for label,basis,coords in [('Q',Q,[(v,u),(c*u,c*v)]),('R',R,[(u,v),(c*v,c*u)])]:
        conds=[qcond(rho,Pj) for Pj in basis]
        for j,Uj in enumerate(conds):
            prob=m/2 if j==0 else (1+t)/4
            assert tr(Uj)==prob and tr(mul(Uj,Y))==0
            for axis,mom in zip((X,Z),coords[int(j>0)]):
                assert tr(mul(Uj,axis))==prob*mom
        IA=entropy(spectrum2(Astate))+entropy([tr(V) for V in conds])-entropy([x for V in conds for x in spectrum2(V)])
        observations[label]=(IA,classical_mi(conds,X),classical_mi(conds,Z))
    gap=(IAB-observations['R'][1]-observations['Q'][2])/D(2).ln()
    pairdata=[]
    for label,basis,observable,flat,active in [('R',R,Z,Pp,Pm),('Q',Q,X,Pm,Pp)]:
        amps=[]
        for sn,W in zip([1,-1],outcomes(observable)):
            rootm=(7*r2/10 if t else A(1))
            branchval=(r2*r3/2 if sn==1 else r2/2)
            rootflag=F(1,10) if t else 0
            root=lin((rootm/2,flat),(rootm*branchval/2,active),(rootflag,P0))
            assert adj(root)==root and sq(root)==bcond(rho,W)
            amps.append(root)
        G=gr(amps,I3)
        H=gr(amps,basis[0])
        pairdata.append((G,H))
        assert all(gr(amps,Rj)==lin((F(1,2),diff(G,H))) for Rj in basis[1:])
        assert tr(G)==1 and det2(G)==(1-t*t)*(2-r3)/16
        assert det2(G).real()>0
        for eigen in [c*(1-h)/2,(1+h)/2]:
            assert det2(lin((1,H),(-eigen,G)))==0
        hhat=((1-h)/(1+t)).real()
        gamma=min(spectrum2(G))
        IA,IX,IZ=observations[label]
        J=IA-IX-IZ
        correction=lambda a,b: (D(a+b)-(D(a*a+b*b)+D(2*a*b)/3).sqrt()-b*hhat)/a
        assert J<0 and correction(1,1)<0 and correction(2,5)<0 and correction(5,2)>0
        bound=(J+(2-D(2).sqrt())*gamma*correction(5,2))/D(2).ln()
        print('t',t,'rank',4+2*i,'retained',label,'hhat',str(hhat)[:22],'gamma',str(gamma)[:22])
        print('J nats',J,'bound bits',bound,'gap bits',gap)
        for r,logline in zip([J,bound,gap],Path(__file__).with_name('examples.txt').read_text().splitlines()[4*i+1:4*i+4]):
            lo,hi=map(D,logline.split()[-2:])
            assert lo<r<hi
    assert pairdata[0]==pairdata[1]
print('Both orientations verified from the full matrix, including both roots and direct entropies.')
