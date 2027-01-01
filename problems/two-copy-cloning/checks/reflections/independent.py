"""Independent replay of reflection-sector and Bernstein checks, no writes."""
from fractions import Fraction as F
from math import comb
from itertools import product
from pathlib import Path
from runpy import run_path

DIR=Path(__file__).resolve().parent
upper=run_path(str(DIR/'transition.py'))
first=run_path(str(DIR/'physical.py'))
PS=[p.v for p in upper['tests']()]
bits=range(2)
R=range(4)

def check(condition,message):
    if not condition:
        raise ArithmeticError(message)

def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True) if x and y),F(0))

def trans(M):
    return list(zip(*M,strict=True))

def mul(A,B):
    t=trans(B)
    return [[dot(row,col) for col in t] for row in A]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def product_sum(A,B,s=1):
    return [[a+s*b for a,b in zip(ra,rb)] for ra,rb in zip(A,B)]

def scale(c,A):
    return [[c*x for x in r] for r in A]

def kron(A,B):
    return [[a*b for a in r for b in s] for r in A for s in B]

def solve(A,b):
    M=[list(r)+list(s) for r,s in zip(A,b)]
    for i in range(len(A)):
        p=M[i][i]
        check(p>0,"positive inverse pivot")
        M[i]=[F(v,p) for v in M[i]]
        for j in range(len(A)):
            if i!=j and M[j][i]:
                f=M[j][i]
                M[j]=[x-f*y for x,y in zip(M[j],M[i])]
    return [r[len(A):] for r in M]

def poly_value(p,u,v,y):
    return sum(c*u**i*v**j*y**k for (i,j,k),c in p.items())

def sectors(a,b,c,y):
    # Read literal endpoint and mixed submatrices from the physical Gram.
    M,N=first['physical'](a,b,c)
    G=scale(F(4,N),M)
    h=[0,2,1,3]
    H=[eye(4)[i] for i in h]
    X=[F(a),F(-b),F(-c),F(0)]
    U=product_sum(eye(4),[[v*w for w in X] for v in X],-2/dot(X,X))
    s=y+2
    f=[int(i==0)+U[i][1] for i in R]
    UHU=mul(U,mul(H,U))
    C=product_sum(kron(H,H),kron(UHU,UHU))
    for i,j,r,k in product(R,repeat=4):
        check(G[32+4*i+j][48+4*h[r]+h[k]]==C[4*i+j][4*r+k], "mixed cross")
    # Check all endpoint rows, including rows declared inactive, for both players.
    for side,aux,g,k in product(bits,bits,bits,R):
        row=G[16*side+8*aux+4*g+k]
        for m,i,j in product(bits,R,R):
            r,t=(j,i) if side else (i,j)
            p=h[k] if m else k
            target=(f[r]*int(p==t) if aux==0 else dot(U[r],f)*U[p][t]) if aux==g else 0
            index=32+16*m+4*(h[i] if m else i)+(h[j] if m else j)
            check(row[index]==target,"mixed to endpoint")
        for bit,l in product(bits,R):
            if g==aux:
                v=G[8*aux+4*g+k][16+8*bit+4*bit+l]
                check(v==int(k==l and aux^((k//2)^(k%2))==bit),"bit flip transfer")
    if a==0:
        return
    x,z=F(c,a),F(b,a)
    r=x+z; u=z-x; D=2+r*r; NN=D+u*u; K=D-u*u
    G0=2+r+u; C0=D+u*(2-r); E=1+r
    L=y*NN+4*D; Q=y*NN+4*u*u
    J=y*NN*NN+16*D*u*u; J2=y*NN*NN+4*K*K; J3=(y+4)*NN*NN
    Z=D*G0
    Pa=E*E/D
    Qp=y*C0*C0/(4*D*L)
    Qm=y*E*E*u*u/(2*D*L)
    Qv=y*E*E/(2*Q)
    Pt=(Z+u*C0)**2/(4*D*NN**2)
    Mt=y*(Z-u*C0)**2/(4*D*J)
    Zp=y*G0*G0/(4*Q)
    Zm=y*(C0+u*G0)**2/(4*J2)
    Zr=y*(C0-u*G0)**2/(4*J3)
    # L_f, transpose and parity projections in the original matrix-unit basis.
    Lf=[[f[i]*int(j==k) for i,j in product(R,R)] for k in R]
    tau=[[int(i==l and j==k) for k,l in product(R,R)] for i,j in product(R,R)]
    W=kron(U,U)
    V=[[r,1,1,0],[2,-r,-r,0],[0,1,-1,0],[0,0,0,1]]
    I=eye(16)
    T=y+3; F0=2*(y+2)/T
    pp=[poly_value(p,r-1,u-1,y) for p in PS]
    for sigma in (1,-1):
        hproj=scale(F(1,2),product_sum(eye(4),H,sigma))
        l=mul(hproj,Lf)
        z=solve(product_sum(scale(s,I),C,-sigma),trans(l))
        for eps,ts in product((1,-1),repeat=2):
            proj=scale(F(1,4),mul(product_sum(I,W,eps),product_sum(I,tau,ts)))
            m=scale(y,mul(l,mul(proj,z)))
            n=mul(V,mul(m,trans(V)))
            check(n==[list(a) for a in trans(n)],"symmetry")
            for i,j in product(R,R):
                if i!=j and {i,j}!={0,1}:
                    check(not n[i][j],"unexpected coupling")
            p,q,v,w=[F(n[i][i],dot(V[i],V[i])) for i in R]
            cross=n[0][1]**2/(2*D*D)
            if sigma==1 and eps==1:
                expected=(Qp+Pa*(ts==1),Qm+(Pt+Mt)*(ts==1),0,Pa/2+Qp,Qp*Qm)
                if ts==1:
                    check(pp[0]==(F0-p)*4*D*L*T,"P0")
                    check(pp[1]==((F0-p)*(F0-q)-cross)*16*D*D*L*T*T*NN*NN*J,"P1")
            elif sigma==1:
                expected=(Zp,Qv+(Zm if ts==1 else Zr),0,Zp,Zp*Qv)
                check(pp[2]==(F0-p)*4*Q*T,"P2")
                idx=3 if ts==1 else 4
                check(pp[idx]==((F0-p)*(F0-q)-cross)*16*Q*T*T*(J2 if ts==1 else J3),"P3/4")
            elif eps==1:
                expected=(0,0,Qv+(Zm+Zr)*(ts==1),0,0)
                if ts==1:
                    check(pp[5]==(F0-v)*4*T*Q*J2*J3,("P5",a,b,c,r,u,v,expected[2],Q,J2,J3,pp[5],(F0-v)*4*T*Q*J2*J3))
            else:
                expected=(0,0,Qm+(Mt if ts==1 else Pt),0,0)
            check(expected==(p,q,v,w,cross),("sector",a,b,c,eps,ts,sigma))

def sector_checks():
    for i,(a,b,c) in enumerate(((1,1,0),(1,1,1),(2,3,-1),(1,-1,0),(2,3,1),
                               (100,129,-4),(4,6,1),(1,0,0),(0,3,-2))):
        sectors(a,b,c,F(1,10**6) if i%2 else F('2.61954873014282'))
    print('Physical Gram transfer and all signs checked at nine normals including the missing chart.',flush=True)


# Second positivity proof on signed quadrants, by splitting the
# absolute coordinates at 1 and inverting those above 1. The high-degree arrays are taken
# from the transition program, independently compared with exact Gram inverses
# above. Shift y, compactify, and certify the new coefficient signs here.
from math import factorial
from collections import defaultdict
shift=F("2.61954873014282")
center=[F(x) for x in (".2506226287548740952416970",
                       ".3316925190409292777891168",
                       "2.6195487301428278221162728")]
small=F(1,10**22)
box=F(1,10**6)


def derivative(p,j):
    out={}
    for idx,coeff in p.items():
        n=idx[j]
        if n:
            key=list(idx)
            key[j]-=1
            out[tuple(key)]=coeff*n
    return out


def contact():
    # Use exact rational inverse, without the printed approximate inverse.
    p=PS[1]
    terms=[p,derivative(p,0),derivative(p,1)]
    deriv=[[derivative(f,j) for j in range(3)] for f in terms]
    J=[[poly_value(q,*center) for q in row] for row in deriv]
    f=[[poly_value(q,*center)] for q in terms]
    def cramer(a,b):
        m=[list(r)+list(s) for r,s in zip(a,b)]
        for k in range(3):
            j=max(range(k,3),key=lambda j:abs(m[j][k]))
            m[j],m[k]=m[k],m[j]
            d=m[k][k]
            check(d!=0,"nonsingular Jacobian")
            m[k]=[t/d for t in m[k]]
            for j in range(3):
                if j!=k:
                    z=m[j][k]
                    m[j]=[x-z*y for x,y in zip(m[j],m[k])]
        return [row[3:] for row in m]
    inv=cramer(J,eye(3))
    check(mul(inv,J)==eye(3),"inverse")
    check(max(abs(q[0]) for q in mul(inv,f))<small/10,"residual")
    def lip(p):
        return sum(poly_value({k:abs(v) for k,v in derivative(p,j).items()},
                              *(x+box for x in center)) for j in range(3))
    error=[[lip(p) for p in row] for row in deriv]
    norm=max(map(sum,mul([[abs(x) for x in row] for row in inv],error)))
    check(small*norm<F(1,100),"local contraction")
    a,b,c=J[1][0],J[1][1],J[2][1]
    a-=box*error[1][0]
    c-=box*error[2][1]
    b=abs(b)+box*error[1][1]
    check(min(a,c)>0 and a*c>b*b,"large square Hessian")
    check(shift<center[2]-small,"positive slope chart")
    for i,sig in enumerate((-1,-1,-1,1,1)):
        part={(j,k,0):v for (j,k,l),v in p.items() if l==i}
        check(sig*poly_value(part,*center)>small*lip(part),"second gate coefficients")
    def endpoint(t):
        e=1+16*t/((t-2)*(t+1))
        return (4+t)/(2*(8+e+t))
    check(F(".23120406541547")<endpoint(2+center[2]-small)
          <endpoint(2+center[2]+small)<F(".23120406541548"),"weight")
    check(J[0][2]-box*error[0][2]>0,"strict increase throughout contact")
    print("Contact and weight rechecked using exact Jacobian inversion.",flush=True)


def cut_rows(M):
    out=[[],[]]
    for row in M:
        left,right=[],[]
        for i in range(len(row)-1,-1,-1):
            left.append(row[0]*2**i)
            right.append(row[-1]*2**i)
            row=[a+b for a,b in zip(row,row[1:])]
        out[0].append(left)
        out[1].append(right[::-1])
    return out


def origin_ok(p,j):
    if any(a+b<2 for a,b in p):
        return False
    t=F(1,2**j-1)
    v=sum(abs(c)*t**(a+b-2) for (a,b),c in p.items() if a+b>2)
    a,b,c=p.get((2,0),0)-v,p.get((1,1),0),p.get((0,2),0)-v
    return min(a,c)>0 and 4*a*c>b*b


def cones(poly,signx,signz,first,tag,chart,reverse):
    # On each raw half-line split the absolute value at 1. Invert each
    # unbounded coordinate separately. Only when BOTH were inverted,
    # resolve simultaneous infinity by ordering the two reciprocals.
    xm=max(i for i,j in poly)
    zm=max(j for i,j in poly)
    p={(xm-i if chart&1 else i,zm-j if chart&2 else j):v*signx**i*signz**j
       for (i,j),v in poly.items()}
    if chart==3:
        lo=min(i+j for i,j in p)
        p={(i+j-lo,i if reverse else j):v for (i,j),v in p.items()}
    M=max(i for i,j in p)
    N=max(j for i,j in p)
    parts=[[0]*(N+1) for i in range(M+1)]
    for (i,j),v in p.items():
        c=v*factorial(i)*factorial(M-i)*factorial(j)*factorial(N-j)
        for k in range(i,M+1):
            parts[k][j]+=c*comb(k,i)
    m=[[sum(row[j]*comb(k,j) for j in range(k+1)) for k in range(N+1)] for row in parts]
    def visit(m,i,j,dep):
        if min(min(r) for r in m)>=0:
            if tag[1]==0:
                for a,b in product((0,1),repeat=2):
                    if m[-a][-b]==0:
                        x,z=i+a,j+b
                        ok=(chart==0 and first and x==z==0) or (
                            chart==1 and x==0) or (chart==2 and z==0) or (
                            chart==3 and (x==0 or z==0))
                        check(ok,("zero finite corner",tag,x,z,dep))
            return 1,0,0,dep
        den=1<<dep
        if chart==0 and first and signx==signz==1:
            if (center[0]-box<F(i,den)<F(i+1,den)<center[0]+box and
                center[1]-box<F(j,den)<F(j+1,den)<center[1]+box):
                return 1,0,1,dep
        if chart==0 and i==j==0 and dep>5 and origin_ok(p,dep):
            return 1,1,0,dep
        check(dep<28,("unproved",tag,signx,signz,i,j,dep))
        res=[visit(trans(block),2*i+l,2*j+k,dep+1)
             for k,half in enumerate(cut_rows(m))
             for l,block in enumerate(cut_rows(trans(half)))]
        return (*(sum(r[h] for r in res) for h in range(3)),max(r[3] for r in res))
    return visit(m,0,0,0)


def positive():
    for h,p in enumerate(PS):
        forms=[]
        for k in range(max(t[2] for t in p)+1):
            q=defaultdict(F)
            for (i,j,n),m in p.items():
                if n>=k:
                    q[i,j]+=m*comb(n,k)*shift**(n-k)
            d=max(n for _,_,n in p)
            q={k:int(z*shift.denominator**d) for k,z in q.items() if z}
            if not q:
                continue
            if h==1:
                check(origin_ok(q,25),"strict shifted quadratic")
            elif k==0:
                check(q.get((0,0),0)>0,"other cycle values")
            for a,b,d in product((1,-1),(1,-1),range(4)):
                for c in range(2 if d==3 else 1):
                    forms.append(cones(q,a,b,h==1 and k==0,(h,k,d,c),d,c))
        print("P",h,"cells",sum(t[0] for t in forms),
              "origin",sum(t[1] for t in forms),
              "contact",sum(t[2] for t in forms),
              "depth",max(t[3] for t in forms),flush=True)



# At first normal coordinate zero, use the representative
# R=large positive, h=rR. Taking the leading terms in the six
# cleared formulas amounts to D=E=1, C=1-r, G=B=1+r. The point
# r=infinity is handled by the top coefficient in r.
def infinity():
    P=upper["P"]
    r=P({(1,0,0):1})
    y=P({(0,0,1):1})
    N=1+r*r
    K=1-r*r
    L=y*N+4
    Q=y*N+4*r*r
    J=y*N*N+16*r*r
    J2=y*N*N+4*K*K
    J3=(y+4)*N*N
    T=y+3
    S=2*(y+2)
    Z=S-T
    G=1+r
    C=1-r
    Y=(4*N*N*S-T*(G+r*C)**2)*J-y*T*N*N*(G-r*C)**2
    p0=4*L*Z-T*y*C*C
    p1=p0*Y-8*Z*T*y*r*r*N*N*J
    p2=4*Q*S-y*T*G*G
    Y2=4*J2*S-y*T*(C+r*G)**2
    Y3=4*J3*S-y*T*(C-r*G)**2
    p3=p2*Y2-8*y*T*S*J2
    p4=p2*Y3-8*y*T*S*J3
    p5=(Y2*Q-2*y*T*J2)*J3-y*T*(C-r*G)**2*J2*Q
    def rec(row,strict,depth=0):
        if min(row)>=0 and (not strict or min(row[0],row[-1])>0):
            return 1
        check(depth<12,"infinite sign")
        return sum(rec(t[0],strict,depth+1) for t in cut_rows([row]))
    for k,(f,m) in enumerate(zip((p0,p1,p2,p3,p4,p5),(2,10,2,6,6,10))):
        check(max(i for i,j,l in f.v)==m, "degree at infinity")
        n=0
        for h in range(1+max(l for i,j,l in f.v)):
            coef=[F(0)]*(m+1)
            for (i,j,l),value in f.v.items():
                if l>=h:
                    coef[i]+=value*comb(l,h)*shift**(l-h)
            for sign in (1,-1):
                row=[coef[i]*sign**i/comb(m,i) for i in range(m+1)]
                n+=rec(row,h==0)
        print("P",k,"at infinity, cells",n,flush=True)

def singular_limit():
    # Degree-four identity for the first fixed gate, independent of the
    # finite difference conversion in the original implementation.
    for y in map(F,(1,2,3,4,5)):
        k=F(5,7)
        j=y+4-4*k*k
        L=y+2+2*k
        a,c=F(3,14),F(3,28)
        p=F(3,2)+a*y/L
        m=F(54,49)+F(24,49)*y/j+c*y/L
        x=a*c*y*y/(L*L)
        cap=(7*y+24)/(4*(y+4))
        check(cap-p==y*y/(4*(y+4)*(7*y+24)), "quadratic entry")
        check(((cap-p)*(cap-m)-x)*(4*(y+4))**2*j*L==
              -4*y*y*(6624+8565*y+1421*y*y)/7**5,"singular determinant")
    print("Singular-corner determinant identity passed.",flush=True)

if __name__=='__main__':
    sector_checks()
    singular_limit()
    contact()
    positive()
    infinity()
