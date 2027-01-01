#!/usr/bin/env python3
"""Independent complex physical contractions and sector audit over Q(i)."""
from fractions import Fraction as Q
from itertools import product
from runpy import run_path
from pathlib import Path


class G:
    __slots__=('x','y')
    def __init__(self,x=0,y=0):
        self.x=x
        self.y=y
    def __add__(self,z):
        if type(z) is G: return G(self.x+z.x,self.y+z.y)
        return G(self.x+z,self.y)
    __radd__=__add__
    def __neg__(self):
        return G(-self.x,-self.y)
    def __sub__(self,z):
        return self+(-z)
    def __rsub__(self,z):
        return z+(-self)
    def __mul__(self,z):
        if type(z) is G: return G(self.x*z.x-self.y*z.y,self.x*z.y+self.y*z.x)
        return G(self.x*z,self.y*z)
    __rmul__=__mul__
    def __eq__(self,z):
        if type(z) is G: return self.x==z.x and self.y==z.y
        return self.x==z and self.y==0
    def __bool__(self): return bool(self.x or self.y)
    def conjugate(self):return G(self.x,-self.y)
    def norm(self):return self.x*self.x+self.y*self.y


def check(ok,what):
    if not ok:raise ArithmeticError(what)


R=range(4)
B=range(2)
signs=(1,-1)
I=[[G(int(i==j)) for j in R] for i in R]
h=[0,2,1,3]
H=[I[i] for i in h]


def dot(p,q):
    return sum((a.conjugate()*b for a,b in zip(p,q) if a and b),G())


def action(A,x):return [sum((a*b for a,b in zip(row,x) if a and b),G()) for row in A]


def add(a,b):return [x+y for x,y in zip(a,b)]


def sc(x,a):return [v*a for v in x]


def kron(v,w):return [x*y for x in v for y in w]


def project(U,g,j):
    return [row[j] for row in U] if g else I[j]


def physical(U):
    """Expand all 64 physical Bell columns with denominator 2 suppressed."""
    columns=[]
    for side,aux,g,k in product(B,B,B,R):
        row={}
        for r,s in product(B,B):
            a,b=(s,r) if side else (r,s)
            f=a^b^aux
            j=2*(a^f)+(b^f)
            tag=(g,k,f,j) if side else (f,j,g,k)
            row[(r,s)+tag]=G(1)
        columns.append(row)
    for m,i,j in product(B,R,R):
        row={}
        for r,s in product(B,B):
            u,v=(s,r) if m else (r,s)
            a,b=project(U,u,i),project(U,v,j)
            if m: a,b=action(H,a),action(H,b)
            for c,d in product(R,R):
                if a[c] and b[d]: row[r,s,u,c,v,d]=a[c]*b[d]
        columns.append(row)
    def gram(row,col):
        return sum((z.conjugate()*col[k] for k,z in row.items() if k in col),G())
    M=[[gram(row,col) for col in columns] for row in columns]
    for i,j in product(range(64),repeat=2):
        if i//16==j//16:
            check(M[i][j]==4*(i==j),"physical insertions")
    f=add(I[0],action(U,I[1]))
    uf=action(U,f)
    C=[row[48:] for row in M[32:48]]
    for i,j in product(R,R):
        col=4*i+j
        v=action(U,action(H,action(U,I[i])))
        w=action(U,action(H,action(U,I[j])))
        check([q[col] for q in C]==add(kron(I[h[i]],I[h[j]]),kron(v,w)),"complex mixed product")
        for side,aux,g,k,m in product(B,B,B,R,B):
            a,b=(j,i) if side else (i,j)
            d=h[k] if m else k
            expected=(f[a].conjugate()*int(b==d) if not aux else
                      uf[a].conjugate()*U[d][b]) if aux==g else G()
            check(M[16*side+8*aux+4*g+k][32+16*m+col]==expected,"endpoint contraction")
        for jbit,ibit in product(B,B):
            flip=(i//2)^(i%2)
            check(M[12*ibit+i][16+12*jbit+j]==int(i==j and ibit^flip==jbit),
                  "endpoint transfer")
    return C,[row[32:48] for row in M[:16]],f


def sample(t,l,z,rank,y):
    # The Householder mixes slot 3 with the first three slots but fixes e0+e1.
    h0=G(Q(1,2),Q(1,2))
    d=[G(1),G(-1),G(-1),z]
    def house(x):return add(x,sc(d,dot(d,x)*Q(-2,dot(d,d).x)))
    w=house(I[0]);b=house([G(),h0,h0,G()])
    m=add(sc(w,Q(3,5)),sc(b,G(0,Q(4,5))))
    p=add(sc(w,G(0,Q(4,5))),sc(b,Q(3,5)))
    q=[G(),-h0,h0,G()]
    n=add(sc(m,t),sc(q,l))
    v=add(sc(m,l),sc(q,-t))
    d3=house(I[3])
    basis=[n,v,p,d3]
    for i,j in product(R,R):check(dot(basis[i],basis[j])==int(i==j),'orthogonal basis')
    neg=[n] if rank==1 else [n,d3]
    U=[[I[i][j]-sum(2*a[i]*a[j].conjugate() for a in neg) for j in R] for i in R]
    check(any(U[3][j] for j in range(3)) or t==0,"fourth-slot witness")
    C,A,f=physical(U)
    k=t*t-l*l
    parity=[-1,1,1,1 if rank==1 else -1]
    units=[]
    def unit(i,j):return kron(basis[i],basis[j])
    for τ in signs:
        units.append((1,1,2 if τ==1 else 4*k*k-2,add(unit(0,0),sc(unit(1,1),τ))))
    for i in (2,3):units.append((1,1,2,unit(i,i)))
    for i,j in product(R,R):
        if i>=j:continue
        for τ in signs:
            ev=(2-4*k*k if τ==1 else -2) if j==1 else (2*k if i==0 else -2*k if i==1 else 2)
            units.append((parity[i]*parity[j],τ,ev,add(unit(i,j),sc(unit(j,i),τ))))
    check(len(units)==16,"spectrum size")
    data=[]
    for eps,τ,ev,x in units:
        check(action(C,x)==sc(x,ev),"direct physical eigenvalue")
        g=action(A,x)
        check(g[4:12]==[G()]*8 and g[12:]==sc(g[:4],eps),"endpoint parity")
        data.append((eps,τ,ev,[dot(a,g[:4]) for a in (p,m,q,d3)],dot(x,x).x))

    s=y+2
    alpha,beta,chi,zeta=[dot(a,f) for a in basis]
    P=chi.norm()
    J=zeta.norm()
    if rank==1:check(J==0,"spectator")
    a=y*beta.norm()/(2*(s+2*k))
    R0=y*alpha.norm()/(2*(s-2*k))
    L=y*l*l/(2*(s+2*k))
    M=y*t*t/(2*(s-2*k))
    b0=(t*alpha+l*beta).norm()*Q(1,2)
    d0=y*(t*alpha-l*beta).norm()/(2*(s+2-4*k*k))
    y0=y*(l*alpha+t*beta).norm()/(2*(s-2+4*k*k))
    z0=y*(l*alpha-t*beta).norm()/(2*(s+2))
    for eps,τ,σ in product(signs,repeat=3):
        Z=[[G() for _ in R] for _ in R]
        for e,r,ev,qv,nx in data:
            if (e,r)!=(eps,τ):continue
            for i,j in product(R,R):
                if (i==2)==(σ<0) and (j==2)==(σ<0):
                    Z[i][j]+=qv[i]*qv[j].conjugate()*(y/(nx*(s-σ*ev)))
        diag=[G() for _ in R]
        off={}
        if σ==1:
            if eps==1:
                diag[0]=a+P*(τ>0)
                diag[1]=L*P+M*J+(b0+d0)*(τ>0)
                diag[3]=a+P/2 if rank==1 else R0+J*(τ>0)
                off[0,1]=a*L*P
                off[1,3]=R0*M*J
            else:
                diag[0]=R0+J/2
                diag[1]=M*P+L*J+(y0 if τ>0 else z0)
                diag[3]=R0 if rank==1 else a+P/2
                off[0,1]=R0*M*P
                off[1,3]=a*L*J
                off[0,3]=P*J/4
        else:
            if eps==1:diag[2]=M*P+L*J+(y0+z0)*(τ>0)
            else:diag[2]=L*P+M*J+(d0 if τ>0 else b0)
        for i in R:
            check(Z[i][i]==diag[i],(rank,eps,τ,σ,i,"diagonal"))
            for j in range(i+1,4):
                check(Z[i][j].norm()==off.get((i,j),0),(rank,eps,τ,σ,i,j,"off diagonal"))
    print("physical sectors",rank,t,l,z.x,z.y,y,"passed",flush=True)


def polynomial():
    pack=run_path(str(Path(__file__).with_name("hermitian.py")))
    pol=[v for name,v,comp in pack['tests']()]
    for a,b,r,y in [(Q(3,5),Q(17,10),Q(3,5),Q(3)),(Q(7,5),Q(7,5),Q(1),Q(16,5)),
                    (Q(0),Q(0),Q(0),Q(2)),(Q(1),Q(2),Q(5,3),Q(47,13))]:
        point=(a,b,r,y)
        vals=[sum(v*a**i*b**j*r**m*y**k for (i,j,m,k),v in p.c.items()) for p in pol]
        N=1+r*r;D=y*N+4;E=y*N+4*r*r;T=y+3;F=2*(y+2)/T
        K=y*N*N+16*r*r;K2=y*N*N+4*(1-r*r)**2;K3=(y+4)*N*N
        rho=(3-a*a)/2; eta=(3-b*b)/2; d=(1-a*b)/2
        c=b+r;g=1+r*a
        A=y*g*g/(4*D);R0=y*c*c/(4*E)
        B=y*r*r/(2*D);V=y/(2*E)
        Y=y*(r*c+g)**2/(4*K2);Z=y*(r*c-g)**2/(4*K3)
        nu=F-(c+r*g)**2/(4*N*N)-y*(c-r*g)**2/(4*K)
        L=B*(F-rho)/(F-rho-A);M=V*(F-eta)/(F-eta-R0)
        H=nu*nu-nu*(L*rho+M*eta)+L*M*d*d
        check(vals[0]==4*H*(4*D*T*(F-rho-A))*(4*E*T*(F-eta-R0))*(4*T*N*N*K)**2,"even")
        check(vals[1]==(F-Y-Z-V*rho-B*eta)*(4*T*D*E*K2*K3),"axis")
        gamma=(a*a+b*b+4*a*b-10)/12
        for k in range(3):
            i=rho-gamma*(k==1);j=eta-gamma*(k==2)
            p=F-R0-j/2;q=F-A-i/2;u=F-Y-V*i-B*j
            h=p*q-i*j/4
            det=h*u-q*R0*V*i-p*A*B*j-y*y*c*g*r*i*j/(8*E*D)
            check(vals[2+3*k:5+3*k]==[p*48*E*T,h*48**2*E*D*T*T,
                     det*48**3*D*D*E*E*K2*T**3],"minors")
    print("All denominator factors passed.")


if __name__=="__main__":
    polynomial()
    for rank in (1,2):
        for t,l,z,y in [(Q(3,5),Q(4,5),G(2,-1),Q(3)),
                        (Q(12,13),Q(5,13),G(-2,3),Q(21,8)),
                        (Q(1),Q(0),G(3,4),Q(16,5)),
                        (Q(0),Q(1),G(1,-1),Q(1,1000))]:
            sample(t,l,z,rank,y)
