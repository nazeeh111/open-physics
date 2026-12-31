from star0 import *
from star1lib import powf,lin,vec,subvars
import sympy as sy

def run(epsilon,H,case):
 h=sy.I/(sy.sqrt(3)*m)
 F={0:[sy.Integer(1),sy.Integer(0),sy.Integer(0)]}
 gs={0:F[0]}
 G={0:S.Q[0]}
 W={0:clean(-cov(S.Bmat(1),G[0],-1)/2)}
 B={0:S.Bmat(1)}
 R=sy.Symbol('R', real=True)
 variables=[R]
 for n in range(1,4):
    rho=n-2
    L=S.Bmat(1)
    s=symbols('u0:12')
    f=[*s[0:3]]
    A=Matrix([[s[3],s[6],s[7]],[s[6],s[4],s[8]],[s[7],s[8],s[5]]])
    Hs=Matrix([[0,s[9],s[10]],[-s[9],0,s[11]],[-s[10],-s[11],0]])
    b=S.Bmat(*f)
    if n>=3:
        q=powf(gs,n-3,Q(-3,2))
        b-=3*S.c*m**2*h**3*Matrix([[q[0],-q[1],0],[-q[2],q[0],0],[0,0,0]])
    X=rho*Hs-cov(L,A,-1)-cov(b,G[0],-1)
    Y=rho**3*A+2*rho*cov(L,A)+cov(L,Hs,-1)+(2*rho-n)*cov(b,G[0])+cov(b,W[0],-1)
    for i in range(1,n):
        X-=cov(B[i],G[n-i],-1)
        Y+=(2*rho-i)*cov(B[i],G[n-i])+cov(B[i],W[n-i],-1)
    O=proj(A)
    if n>=2:
        P=powf(F,n-2,Q(-2,3))
        O=[O[i]-sum(epsilon[(j+2-k)%3]*P[k] for k in range(3)) for i,j in enumerate([0,2,1])]
    P=powf({**F,n:f},n,Q(1,3))
    U=3*sum(P[i]*epsilon[-i] for i in range(3))+3*h*powf(gs,n-1,Q(-1,2))[1]
    eqs=vec(X)+lin(Y)+O+[S.tr(A)-(R if n==2 else 0)]
    mat,rhs=sy.linear_eq_to_matrix(eqs,s)
    rr,pivs=mat.row_join(rhs).rref(simplify=expand)
    if 12 in pivs:
      raise ValueError('Inconsistent coefficient equations')
    free={s[k]:sy.Symbol('R%d_%d'%(n,k)) for k in range(12) if k not in pivs}
    subst=free.copy()
    for k,j in enumerate(pivs):
        subst[s[j]]=expand(rr[k,12]-sum(rr[k,l]*free[s[l]] for l in range(12) if l not in pivs))
    variables.extend(free.values())
    P=factor(U.subs(subst))
    F[n]=subvars(f,subst); B[n]=subvars(b,subst); G[n]=subvars(A,subst); W[n]=subvars(Hs,subst)
    gs[n]=[G[n][0,0],-2*G[n][0,1],G[n][1,1]]
    if n==1:
        assert P==0 and F[n]==[0,0,0]
    if n==2:
        assert P==0 and F[n]==[0,0,0]
        assert factor(G[n][0,1]-(3*R-epsilon[0])/16)==0
    if n==3:
        assert factor(F[n][0]-3*h/8)==0
        assert factor(P-3*h*(3*R+epsilon[0])/16)==0
    print(case,n, 'free',list(free.values()),'pot',P,'F',F[n],'G',lin(G[n]),'H',vec(W[n]))
S=Star(sy.Integer(1))
S.c=sy.Integer(1)
S.r=sy.Integer(9)
m=Q(3,8)
for ep in [[1,0,0],[symbols('u'),symbols('v'),symbols('w')]]:
    run(list(map(sy.sympify,ep)),0,ep)
