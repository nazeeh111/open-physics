"""Exact sign checks for the transition in the reflection family."""
from math import comb, factorial
from fractions import Fraction as Q


class P:
    def __init__(self, v):
        self.v={k:a for k,a in v.items() if a}
    @staticmethod
    def of(x):
        return x if isinstance(x,P) else P({(0,0,0):x})
    def __neg__(self):
        return P({k:-v for k,v in self.v.items()})
    def __add__(self,o):
        d=self.v.copy()
        for k,v in P.of(o).v.items():
            d[k]=d.get(k,0)+v
        return P(d)
    __radd__=__add__
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return o+(-self)
    def __mul__(self,o):
        v={}
        z=P.of(o).v
        for (i,j,k),a in self.v.items():
            for (l,m,n),b in z.items():
                key=i+l,j+m,k+n
                v[key]=v.get(key,0)+a*b
        return P(v)
    __rmul__=__mul__
    def __pow__(self,n):
        a=P.of(1)
        for i in range(n):
            a*=self
        return a


def tests():
    x=P({(1,0,0):1})
    z=1+P({(0,1,0):1})
    y=P({(0,0,1):1})
    R=1+x
    h=z
    D=2+R*R
    N=D+h*h
    K=D-h*h
    C=D+h*(2-R)
    G=2+R+h
    B=D*G
    E=1+R
    L=y*N+4*D
    Q0=y*N+4*h*h
    J=y*N*N+16*D*h*h
    J2=y*N*N+4*K*K
    S=2*(y+2)
    T=y+3
    # even, symmetric, even
    Z=D*S-E**2*T
    W=4*D*N*N*S-(B+h*C)**2*T
    Y=J*W-T*y*N*N*(B-h*C)**2
    Z1=4*L*Z-T*y*C*C
    yield Z1
    yield Z1*Y-8*Z*T*y*h*h*E*E*N*N*J
    # odd, symmetric, even, using e-1
    Z2=4*Q0*S-y*T*G**2
    Y2=4*J2*S-y*T*(C+h*G)**2
    yield Z2
    yield Z2*Y2-8*E**2*y*T*S*J2
    # odd, skew, even
    J3=(y+4)*N*N
    Y3=4*J3*S-y*T*(C-h*G)**2
    yield Z2*Y3-8*E**2*y*T*S*J3
    # even, symmetric, odd
    yield (Y2*Q0-2*E**2*y*T*J2)*N*N*(y+4)-y*T*(C-h*G)**2*J2*Q0



def diff(p,h):
    out={}
    for k,t in p.v.items():
        if k[h]:
            l=list(k)
            l[h]-=1
            out[tuple(l)]=t*k[h]
    return P(out)


def evaluate(p,X,L):
    m=max(sum(k) for k in p.v)
    a,b,c=[[x**i for i in range(m+1)] for x in X]
    d=[L**j for j in range(m+1)]
    return Q(sum(v*a[i]*b[j]*c[k]*d[m-i-j-k] for (i,j,k),v in p.v.items()),d[m])


unit=10**25
point=(2506226287548740952416970,3316925190409292777891168,
       26195487301428278221162728)
ylo=Q("2.61954873014282")
close=Q("0.000001")


def check(ok,message):
    if not ok:
        raise ArithmeticError(message)


def contact(f):
    # E, E_R, E_h on coordinates (R-1,h-1,s-2)
    F=[f,diff(f,0),diff(f,1)]
    J=[[diff(p,i) for i in range(3)] for p in F]
    B=[[-8333744573286567908,639738670129204154,607325780509765718],
       [-16509604838087892673,607325780509765718,2338207626830140451],
       [5264583990668073883,0,0]]
    B=[[Q(x,unit) for x in row] for row in B]
    at=lambda p:evaluate(p,point,unit)
    def bound(p):
        z=P({idx:abs(coef) for idx,coef in p.v.items()})
        return evaluate(z,[34,34,262],100) if z.v else 0
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y,strict=True))
    F0=[at(p) for p in F]
    J0=[[at(p) for p in row] for row in J]
    norm=max(sum(abs(x) for x in row) for row in B)
    defect=max(sum(abs(int(i==j)-dot(row,col))
                   for j,col in enumerate(zip(*J0))) for i,row in enumerate(B))
    check(all(Q(x,unit)+close<y for x,y in zip(point,[Q(".34"),Q(".34"),Q("2.62")])),
          "bounds on arguments")
    err=max(sum(bound(diff(p,k)) for k in range(3)) for row in J for p in row)
    radius=Q("1e-22")
    check(max(abs(dot(row,F0)) for row in B)<radius/10,"center residual")
    check(defect+3*norm*radius*err<Q(".01"),"contraction")
    check(J0[1][0]-close*err>20*10**6 and J0[2][1]-close*err>5*10**6
          and abs(J0[1][1])+close*err<6*10**6,"positive Hessian")
    check(Q(point[2],unit)-radius>ylo,"lower shift")
    # Signs at the exact algebraic gate, ascending in y=s-2.
    for i,sign in enumerate([-1,-1,-1,1,1]):
        p=P({(k,l,0):v for (k,l,j),v in f.v.items() if j==i})
        check(sign*at(p)>radius*(bound(diff(p,0))+bound(diff(p,1))),
              "coefficient at gate")
    print("Unique contact in radius",radius,"positive Hessian in radius",close)


def near(path):
    if path[:4]!=(1,0,1,1) or len(path)<22:
        return False
    u=v=0
    den=1
    for i,j in path[5:]:
        u,v,den=2*u+i,2*v+j,2*den
    if u+1==den:
        return False
    for h in [Q(u,den),Q(u+1,den)]:
        for k in [Q(v,den),Q(v+1,den)]:
            args=(h*k,h) if path[4]==0 else (h,h*k)
            if any(abs(t/(1-t)-Q(x,unit))>=close
                   for x,t in zip(point,args)):
                return False
    return True


def split(row):
    a,b=[],[]
    n=len(row)-1
    while row:
        a.append(row[0]<<n)
        b.append(row[-1]<<n)
        row=[x+y for x,y in zip(row,row[1:])]
        n-=1
    return a,b[::-1]


def verify(matrix,dep=0,path=()):
    if all(min(row)>=0 for row in matrix):
        return 1,dep
    if near(path):
        return 1,dep
    if dep>=27:
        raise ArithmeticError(("failed sign",path))
    n,d=0,dep
    for j,m in enumerate(zip(*(split(r) for r in matrix))):
        for i,w in enumerate(zip(*(split(r) for r in zip(*m)))):
            nn,dd=verify(list(zip(*w)),dep+1,path+((i,j),))
            n,d=n+nn,max(d,dd)
    return n,d


def table(pol,shift):
    a,b=shift.numerator,shift.denominator
    degree=max(k for i,j,k in pol.v)
    for k0 in range(degree+1):
        x={}
        for (i,j,k),v in pol.v.items():
            if k<k0:
                continue
            x[i,j]=x.get((i,j),0)+v*comb(k,k0)*a**(k-k0)*b**(degree-k)
        yield {k:v for k,v in x.items() if v}


def convert(poly,left,right,order):
    # On the unit square use (a,ab) or (ab,a), then divide out the radial zero.
    M=max(i for i,j in poly)
    low=min(i+j for i,j in poly)
    m=max(i+j for i,j in poly)-low
    n=max(k[order] for k in poly)
    A=[[0]*(n+1) for _ in range(m+1)]
    for (i,j),v in poly.items():
        a=i+j-low
        b=(i,j)[order]
        c=v*left**i*right**(M-i)*factorial(a)*factorial(m-a)
        for k in range(a,m+1):
            A[k][b]+=c*comb(k,a)
    mat=[]
    for row in A:
        B=[z*factorial(j)*factorial(n-j) for j,z in enumerate(row)]
        mat.append([sum(B[j]*comb(l,j) for j in range(l+1)) for l in range(n+1)])
    return mat


def unbound(poly,xsign,zsign):
    # Pull R-1 and h-1 back along signed half-lines from two unit intervals.
    I=max(i for i,j in poly)
    J=max(j for i,j in poly)
    u={}
    for (i,j),v in poly.items():
        for k in range(i,I+1):
            u[k,j]=u.get((k,j),0)+v*xsign**i*zsign**j*comb(I-i,k-i)*(-1)**(k-i)
    r={}
    for (i,j),v in u.items():
        for l in range(j,J+1):
            r[i,l]=r.get((i,l),0)+v*comb(J-j,l-j)*(-1)**(l-j)
    return {k:v for k,v in r.items() if v}


def run(shift=ylo):
    check(shift==ylo,"fixed transition check")
    for i,p in enumerate(tests()):
        if i==1:
            contact(p)
            check(all(a+b>=2 for a,b,c in p.v),"double cycle zero")
            def origin(poly):
                return P({(0,0,j):a for (k,l,j),a in poly.v.items() if not k and not l})
            h00=origin(diff(diff(p,0),0))
            h01=origin(diff(diff(p,0),1))
            h11=origin(diff(diff(p,1),1))
            for pp in (h00,h00*h11-h01*h01):
                check(all(row.get((0,0),0)>0 for row in table(pp,shift)),"cycle Hessian")
        else:
            coeffs=[row.get((0,0),0) for row in table(p,shift)]
            check(coeffs[0]>0 and min(coeffs)>=0,"other sectors at cycle")
        cases=leaves=depth=0
        for j,q in enumerate(table(p,shift)):
            if not q:
                continue
            for a,b in [(1,1),(-1,1),(1,-1),(-1,-1)]:
                r=unbound(q,a,b)
                for o in range(2):
                    n,d=verify(convert(r,1,1,o),path=(i,j,a,b,o))
                    cases+=1
                    leaves+=n
                    depth=max(depth,d)
        print(i,cases,leaves,depth,flush=True)


if __name__=="__main__":
    run()
