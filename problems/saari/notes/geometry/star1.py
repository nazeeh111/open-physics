"""Formal coefficient test for a four-body star at d=2/3."""
from star0 import *
import sympy as sy
from functools import lru_cache
N=8
D=Q(2,3); K=D+1; m=Q(6,25); S=Star(D)
h=symbols('h')
I=sy.Integer
u,v,w=symbols('x y z')
B={0:S.Bmat(1)}
G={0:S.Q[0]}; W={0:S.H[0]}
F={0:[I(1),I(0),I(0)]}
gs={0:F[0]}
variables=[]
from star1lib import subvars,powf,lin,vec
def step(n):
    t=Q(n,3)
    rho=t-K
    L=S.Bmat(1)
    s=symbols('u0:12')
    f=[*s[0:3]]
    A=Matrix([[s[3],s[6],s[7]],[s[6],s[4],s[8]],[s[7],s[8],s[5]]])
    H=Matrix([[0,s[9],s[10]],[-s[9],0,s[11]],[-s[10],-s[11],0]])
    b=S.Bmat(*f)
    X=rho*H-cov(L,A,-1)-cov(b,G[0],-1)
    Y=rho*(rho**2-1)*A+2*rho*cov(L,A)+cov(L,H,-1)+(2*rho-t)*cov(b,G[0])+cov(b,W[0],-1)
    for i in range(1,n):
        X-=cov(B[i],G[n-i],-1)
        Y+=(2*rho-Q(i,3))*cov(B[i],G[n-i])+cov(B[i],W[n-i],-1)
    O=proj(A)
    if n>=6:
        R=powf(F,n-6,Q(-2,3))
        O=[O[i]+3*m*m*h*h*R[-i] for i in range(3)]
    U=3*powf({**F,n:f},n,Q(1,3))[1]
    if n>=3: U+=3*h*powf(gs,n-3,Q(-1,2))[1]
    eqs=vec(X)+lin(Y)+O
    if n==2: eqs.append(f[1]-1)
    mat, rhs=sy.linear_eq_to_matrix(eqs,s)
    rr,pivs=mat.row_join(rhs).rref(simplify=expand)
    if 12 in pivs:
      print('FAIL forced',n,[factor(rr[i,12]) for i in range(len(pivs)) if pivs[i]==12]);return False
    free={s[k]:sy.Symbol('R%d_%d'%(n,k)) for k in range(12) if k not in pivs}
    subst=free.copy()
    for k,j in enumerate(pivs):
        subst[s[j]]=expand(rr[k,12]-sum(rr[k,l]*free[s[l]] for l in range(12) if l not in pivs))
    variables.extend(free.values())
    P=factor(U.subs(subst))
    F[n]=subvars(f,subst); B[n]=subvars(b,subst); G[n]=subvars(A,subst); W[n]=subvars(H,subst)
    gs[n]=[G[n][0,0],-2*G[n][0,1],G[n][1,1]]
    if n==5:
        assert list(map(str,variables))==['R3_11','R5_6','R5_9']
        x,y,_=variables
        assert factor(P+3*(16*x+75*h)/100)==0
        assert factor(S.tr(G[n])-50*y/9)==0
        print('Order 5 potential',P,'trace', S.tr(G[n]))
        rep={x:-75*h/16,y:I(0)}
        for j in range(1,n+1):
            for L in [F,B,G,W,gs]:
                L[j]=subvars(L[j],rep)
    elif n==8:
        print('Order 8 potential',P,'trace', S.tr(G[n]))
        obstruction=factor(S.tr(G[n])-Q(25,9)*P)
        print('linear combination',expand(obstruction))
        assert expand(obstruction-Q(2684163,64000)*h**2-Q(2075,1458))==0
    else:
        assert P==(1 if n==2 else 0)
        assert S.tr(G[n])==(Q(-25,6) if n==2 else 0)
    print('step',n, 'free',list(free.values()),'F',F[n],'G',lin(G[n]),'H',vec(W[n]))
    return True
for i in range(1,N+1): assert step(i)
