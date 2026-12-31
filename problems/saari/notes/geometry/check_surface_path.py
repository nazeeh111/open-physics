"""Necessary leading path velocity equations on the infinity conic."""
from check_surface_star import *
import check_surface_star as base
def path(mass,h):
    # Relative vectors 12,23,34 oriented from lower to higher label.
    M=sum(mass)
    T=[[(sum(mass[:min(i,j)+1])*sum(mass[max(i,j)+1:])*inv(M))%p for j in range(3)]for i in range(3)]
    force=rem(mul(inverse(T),diag([mass[i]*mass[i+1]for i in range(3)])))
    c=-(T[0][1]+T[0][2]*h)*inv(T[1][2])%p
    G=[[0,1,h],[1,0,c],[h,c,0]]
    Ginv=inverse(G)
    a=-(T[0][1]+T[0][2]*h)*inv(T[0][1]+T[1][2]*c)%p
    def V(x,y,z,t):
        K=[[0,x,y],[-x,0,z],[-y,-z,0]]
        return plus(diag([t,a*t,0]),mul(Ginv,K))
    def evaluations(v):
        A=V(*v)
        H=mul(G,A)
        Q=mul(trans(A),H)
        q1=tr(mul(T,Q))
        q2=tr(mul(mul(T,G),mul(T,Q)))-tr(mul(mul(T,H),mul(T,H)))
        return [q1%p,q2%p]
    basis=eye(4)
    C=[evaluations(u)for u in basis]
    Ls=[]
    for b in range(2):
        Ls.append([[(evaluations([x+y for x,y in zip(basis[i],basis[j])])[b]-C[i][b]-C[j][b])%p for j in range(4)]for i in range(4)])
    return G,T,V,Ls,force
mass=(2,3,5,7)
G,T,V,Ls,force=path(mass,3)
def mon(d,n=4):
    if n==1:
        yield (d,)
    else:
        for a in range(d+1):
            for b in mon(d-a,n-1):yield (a,)+b
def red(a,b):
    return [(a,b,0,0,1)]
base.reduce_power=red
K=V(*vecvars())
H=mul(G,K)
L=mul(trans(K),H)
q1=tr(mul(T,L))
q2=tr(mul(mul(T,G),mul(T,L)))-tr(mul(mul(T,H),mul(T,H)))
R1=L[0][0]*inv(force[0][1]*G[0][1])
R3=L[2][2]*inv(force[2][1]*G[2][1])
Y=(3*H[1][0]+H[0][1])*inv(G[0][1])-(3*H[1][2]+H[2][1])*inv(G[2][1])
def macaulay(Ps,d):
    keys=list(mon(d))
    pos={x:i for i,x in enumerate(keys)}
    def rows():
        for P in Ps:
            for m in mon(d-P.degree()):
                Q=P*Poly({m:1})
                yield sum(v<<(2*BITS*pos[k])for k,v in Q.d.items())
    r=rank(rows(),len(keys))
    print("degree",d,"rank",r,"of",len(keys),flush=True)
    return len(keys)-r
print("Gram",G,"force",force)
assert macaulay([q1,q2,R1-R3,Y],4)==0
