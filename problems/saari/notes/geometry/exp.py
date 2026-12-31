"""Sparse formal solution over Q(i,r)[a,a^-1,E,h,k], r^3=2."""
from fractions import Fraction as Q
from collections import defaultdict
class P:
 def __init__(self,x=0):
    if isinstance(x,dict): self.d=x
    elif isinstance(x,P): self.d=x.d
    else: self.d={(0,)*6:Q(x)} if x else {}
 def __add__(self,y):
    y=P(y)
    if not y.d:return self
    if not self.d:return y
    r=self.d.copy()
    for u,v in y.d.items(): r[u]=r.get(u,0)+v
    return P({u:v for u,v in r.items() if v})
 __radd__=__add__
 def __neg__(self):return P({u:-v for u,v in self.d.items()})
 def __sub__(self,y):return self+(-P(y))
 def __rsub__(self,y):return y+(-self)
 def __mul__(self,y):
    y=P(y)
    if not y.d or not self.d:return P()
    u=defaultdict(int)
    for (i,j,p,q,h,k),v in self.d.items():
        for (ii,jj,pp,qq,hh,kk),w in y.d.items():
            z=v*w
            if i+ii>=2:z=-z
            if j+jj>=3:z*=2
            u[((i+ii)%2,(j+jj)%3,p+pp,q+qq,h+hh,k+kk)]+=z
    return P({a:b for a,b in u.items() if b})
 __rmul__=__mul__
 def __pow__(self,n):
    if n<0:
        assert len(self.d)==1
        (i,j,p,q,h,k),v=next(iter(self.d.items()))
        assert q==h==k==0
        return P({(i,(-j)%3,-p,0,0,0):Q(-1 if i else 1,2 if j else 1)/v})**(-n)
    if n==0:return P(1)
    if n==1:return self
    return (self**(n//2))*(self**(n//2))*(self if n%2 else P(1))
 def __truediv__(self,y):return self*(P(y)**-1)
 def __rtruediv__(self,y):return P(y)*(self**-1)
 def __str__(self):return ' + '.join(str(v)+''.join('*'+x+('^'+str(n) if n!=1 else '') for x,n in zip('iraEhk',u) if n) for u,v in sorted(self.d.items())) or '0'
 def mon(self):
    return sorted(set(u[2:] for u in self.d))
I,r,a,E,h,k=[P({tuple(int(j==j0) for j in range(6)):Q(1)}) for j0 in range(6)]
q=2*r
b=q/(2*a)
def pv(x):return (x if isinstance(x,P) else P(x))
def series(a0=0): return defaultdict(P, {0:pv(a0)})
def conv(A,B,j):return sum((A.get(i,P())*B.get(j-i,P()) for i in A if j-i in B),P())
def power(y,base,j,exp=Q(-3,2)):
    # caller supplies normalized base of constant coefficient 1
    return sum((((exp+1)*i-j)*base[i]*y[j-i] for i in range(1,j+1)),P())/j
def matrix_sol(A,B,C,D,X,Y):
    det=A*D-B*C
    assert det.d
    return ((D*X-B*Y)/det,(A*Y-C*X)/det)
def run(signs,nmax,show=False):
    """Branch signs, normalized u^-_0=1, w^+_0=1. Physical derivative divided by sigma."""
    plus,minus=signs
    sig={(1,1):P(1),(1,-1):P(plus),(-1,1):I,(-1,-1):minus*I}
    # triples ordered -, +, normal; indices on the same row shift by j
    u=[series(1),series(Q(1,2)),series(h)]
    v=[series(a),series(b),series(k)]
    w=[series(E),series(1),series(0)]
    su=[-2,2,2];sv=[-1,1,1];sw=[0]*3
    def dot(U,V,S,T,j):
        return sum((conv(U[i],V[l],j-S[i]-T[l]) for i,l in [(0,1),(1,0),(2,2)]),P())
    # pairs x and v have square P, Q respectively
    P0=series(1);Q0=series(1);Fp=series(1);Fq=series(1)
    cross={d:series(1) for d in sig}; forc={d:series(1) for d in sig}
    residual={}
    def crossadd(j):
        for (e,d),c in sig.items():
            v0=dot(w,w,sw,sw,j-2)+(dot(u,u,su,su,j-2)+dot(v,v,sv,sv,j-2))/4
            v0+=e*dot(u,w,su,sw,j-2)+d*dot(v,w,sv,sw,j-2)+e*d*dot(u,v,su,sv,j-2)/2
            cross[e,d][j]=v0/e
            forc[e,d][j]=power(forc[e,d],cross[e,d],j)
    def remote(var,i,j):
        # d_ij=w+e u/2+d v/2, D^2 u=4P^-3/2 u+2 sum e d_ij/r^3
        val=P()
        for (e,d),c in sig.items():
            f=forc[e,d]
            r0=conv(f,w[i],j-3)+e*conv(f,u[i],j-3-su[i])/2+d*conv(f,v[i],j-3-sv[i])/2
            val+=[2*e,2*d,2][var]*c**3*r0
        return val
    for n in range(1,nmax+1):
        for i in range(3): w[i][n]=remote(2,i,n)/(n*n)
        # cross inverse cube to n-1 already known
        # homogeneous equations solved simultaneously in both null components
        def stage(vec,sh,S,F,length,base,natural,var):
            S[n]=dot(vec,vec,sh,sh,n)/length
            F[n]=power(F,S,n)
            U,V=vec[0][0],vec[1][0]
            J=natural**2
            A=P((n-natural)**2-J)+3*J*U*V/length
            B=3*J*U*U/length
            C=3*J*V*V/length
            D=P((n+natural)**2-J)+3*J*U*V/length
            R=J*conv(F,vec[0],n)+remote(var,0,n+sh[0])
            T=J*conv(F,vec[1],n)+remote(var,1,n+sh[1])
            if n==natural:
                residual[n,'reg']=A*T-C*R
                # outgoing radial coefficient via inertia; other vector solved first.
                X=vec is u
                other=v if X else u
                os=sv if X else su
                const=dot(other,other,os,os,n)+2*dot(w,w,sw,sw,n)+S[n]*length
                z,y=matrix_sol(A,B,2*V,2*U,R,-const)
            else:
                z,y=matrix_sol(A,B,C,D,R,T)
            vec[0][n]=z;vec[1][n]=y
            S[n]=dot(vec,vec,sh,sh,n)/length
            F[n]=power(F,S,n)
            vec[2][n]=(J*conv(F,vec[2],n)+remote(var,2,n+sh[2]))/((n+natural)**2-J)
        if n!=2:stage(u,su,P0,Fp,P(1),None,2,0)
        stage(v,sv,Q0,Fq,q,None,1,1)
        if n==2:stage(u,su,P0,Fp,P(1),None,2,0)
        residual[n,'trace']=P0[n]+q*Q0[n]+2*dot(w,w,sw,sw,n)
        crossadd(n)
        if not show: continue
        for l in ('reg','trace'):
            if (n,l) in residual:
                e=residual[n,l]
                print(n,l,len(e.d),len(e.mon()),sorted({v[1:] for v in e.mon()}),flush=True)
    return residual

if __name__ == '__main__':
    for label,flags in zip('ABC',[(1,1),(1,-1),(-1,-1)]):
        print(label)
        run(flags,10 if label=='C' else 4,show=True)
