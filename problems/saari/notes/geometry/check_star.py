"""Exact generic/nonidentity specializations for the spatial pole-star argument."""
import sympy as s
from sympy import Matrix as Mat
from itertools import combinations
x,y,j=s.symbols("x y j")
m,n,o=2,3,5
q=-(m*n +m*o*y)/(n*o)
F=(m+n)+(m+o)*y**3+(n+o)*q**3
D=(m+n+o)*(m*y**3+n*q**3+o*y**3*q**3)
C=m*n*y**2*q**2 + m*o*q**2 + n*o*y**2
H=4*y**2*q**4-(y**2*q**2+q**2-y**2)**2
for a,b,da,db in ((D,F,6,3),(D,H,6,8),(D,C,6,4)):
    assert s.degree(a,y)==da and s.degree(b,y)==db
    assert s.resultant(a,b,y)!=0
R=s.Poly(s.resultant(C,j*D-F**2,y),j)
assert R.degree()==4 and R.discriminant()!=0
print("Singular inner limits: three nonzero resultants and a square-free quartic.")
def parameters(p,q):
    f,g=p**(-3),q**(-3)
    A=p**2
    h=(1+A-q**2)/2
    G=Mat([[1,h],[h,A]])
    M=Mat([f,g,f*g]).cross(Mat([h*(f-1),(1-h)*(1-g),(h-A)*(f-g)]))
    m,n,o=M
    T=m+n+o
    def force(P,F,V):
        return Mat([[ (m+n)*P+o*V,n*(P-V)],[o*(F-V),(m+o)*F+n*V]])
    L=force(1,f,g)
    lam=L.trace()
    assert (G*L).is_symmetric() and L.det()==0
    assert L[0,0]!=0 and G.det()!=0 and lam!=0 and T!=0
    row=L[:1,:]/L[0,0]
    assert row*L==lam*row
    Q=Mat([-(n+o*row[1])/T,1-(n+o*row[1])/T,row[1]-(n+o*row[1])/T])
    assert all(val!=0 for val in Q)
    sq=(-2*Q).applyfunc(lambda v:1/v)
    a,b,c=s.symbols("a b c")
    K=Mat([[a,(a+b-c)/2],[(a+b-c)/2,b]])
    dL=force(-s.Rational(3,2)*a,-s.Rational(3,2)*b/p**5,-s.Rational(3,2)*c/q**5)
    e=L[:,0]
    conditions=Mat([(m*n*a+m*o*b+n*o*c)/T,m*n*a +m*o*b*f+n*o*c*g,(e.T*G*dL*e)[0]])
    assert conditions.jacobian([a,b,c]).det()!=0
    v=s.symbols("v0:4")
    t=s.symbols("t0:3")
    J=Mat(2,2,v)
    Z=Mat([[t[0],t[1]],[t[1],t[2]]])
    z=s.symbols("z0:3")
    E=Mat([zi*si for zi,si in zip(z,sq)])
    B=row.T*Mat([[E[1]-E[0],E[2]-E[0]]])
    S=(M.T*Mat(z))[0]
    s2=-lam/4
    def top(A):return [A[0,0],A[0,1],A[1,1]]
    A=Mat([*top(K-J-J.T),*(J-Z+(K*L+G*dL)/s2-B),
           *top(Z+(L.T*J+J.T*L)/s2+2*(B+B.T))])
    VV=[a,b,c,*v,*t]
    AA=A.jacobian(VV)
    BB=-A.jacobian(z)
    print("p q",p,q,"masses",*M,"J",lam,"rank",AA.rank(),"S =",S)
    assert AA.det()!=0
    sol=AA.inv()*BB
    f1=(conditions[0]-S).subs(dict(zip(VV,sol*Mat(z)))).expand()
    f2=(conditions[1]-2*s2*S).subs(dict(zip(VV,sol*Mat(z)))).expand()
    for ff in (f1,f2):
        W=[ff.coeff(zi)**2*si for zi,si in zip(z,sq)]
        R=2*sum(a*b for a,b in combinations(W,2))-sum(a**2 for a in W)
        print("Residual nonzero",R!=0)
        assert R!=0
parameters(s.Integer(2),s.Integer(4))
