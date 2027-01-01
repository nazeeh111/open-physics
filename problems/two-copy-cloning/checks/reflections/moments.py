"""Symbolic cross-checks. Run with python3 -IB moments.py."""
from pathlib import Path
from runpy import run_path

P=run_path(str(Path(__file__).with_name("curvature.py")))["P"]
x,z,p=(P({tuple(int(j==i) for j in range(3)):1}) for i in range(3))

def diff(f,j):
    a={}
    for k,c in f.items():
        if k[j]:
            a[k[:j]+(k[j]-1,)+k[j+1:]]=c*k[j]
    return P(a)

def check(v):
    if v:
        raise ValueError(list(v.items())[:3])

h=1+x
b=1-z
D=h*b+p*p
T=h+b
R=h*D-b
C=D**2-b**2+p**2
G=T**2-(D+1)**2
K=h*D*T

# At most quadratic in the multiplier, so interpolation is exact.
for lam in (-1,0,1):
    delta=h*lam-p
    A0=D*T+p*delta*b
    A1=-h*delta*b
    A2=-h*delta*p
    check(h*A0+p*A1-K)
    check(b*A2-p*A1)
    check(-p*A0+T*A1+p*A2+lam*K)
    num=x*x*D*T+delta**2*R
    check(A0*x*(x-lam*p)+A1*(x*(p-lam*z)+p*(x-lam*p))
          +A2*p*(p-lam*z)+x*lam**2*K-num)
    fx,fz,fp=(diff(num,i)*K-num*diff(K,i) for i in range(3))
    Y=R*D*T-delta*p*b*T
    check(fz-(h*delta)**2*C)
    check(fp+2*h*delta*Y)
    check((fx-lam**2*K**2)*C-Y**2-h**2*D**2*G*(p+b*lam)**2)
    check(-p*Y-h*delta*C*b-h*R*D*(-p-b*lam))
    check((h*delta*C-lam*Y)*(-p)*T
          -(-p-b*lam)*((h*C-D*R)*h*delta-p*Y))
print("Lyapunov, moment gradients and slopes verified")

# Re-expand the directional logarithmic derivative. The final subtracted
# square is separate in (9). Degree in U is at most two.
h,B,D=x,z,p
b=-B
T=h+b
R=h*D-b
Z=D-h*b
C=D**2-b**2+Z
G=T**2-(D+1)**2
V=h*T-D-1
for U in (-1,0,1):
    k=Z*(b-2*U)-h*U**2
    n=Z-U**2
    lhs=C*T*(T*n-(D+1)*k)-G*C*n-G*T*(D*k+b*U**2-U*Z)-G*U*((h+U)*C-D*R)
    rhs=R*V*T*U**2+2*(D*V+C)*U*Z*T+(D+1)*(D+1-b*T)*C*Z-D*b*G*Z*T
    check(lhs-rhs)
check(h*C*(D*V+C)-B*T*R*V-R**2*T*(D+1))
print("curvature and derivative at U_star verified")

# The quantitative test is a polynomial identity followed by an integer sign.
u=x
N=3+u**2
T=N**2+6*u
Z=3+2*u*N
A=3*(3+u)**4*T*Z+3*(9-u**2)**2*N**2*Z+48*u**3*N**2*T
B=2*(1+u)**2*A-3*(36*(1+u)**2+12*u*(1+u)+4*u**2)*N**2*T*Z
coef=[17388,30240,28188,16704,14004,2880,2688,120,192]
check(B-u**3*(4860+1944*u-sum(c*u**j for j,c in enumerate(coef,2))))
if sum(c*3**(10-j) for j,c in enumerate(coef,2))>=3490*3**10:
    raise ValueError("lower witness")
print("strict quantitative comparison verified")

# The interval changes of variables hold identically, including arbitrarily
# small positive u. The common loss and e^2/3 terms cancel in the first test.
r,u,a=x,z,p
N=1+r*r
for t,q in ((P(1),r),(r,P(1))):
    H=t*t+u*N
    E=1+u
    check((u+a*a*E)*H-u*E*(t+q*a)**2-(t*a*E-u*q)**2)
    check((t+q*a)**2-N*a*a-N+(q-t*a)**2)
alpha,n,d=x,z,p
m=1-alpha
B=m*n-d
check(d*d-alpha**2*B*B+m*alpha*n
      -m*((1-alpha*m*n+2*alpha*d)*alpha*n+(1+alpha)*d*d))
print("normalization identities verified")

# Direct rational tensor tests, independent of the directional identities.
# Compress both Bell-sector quadratic forms to the six symmetric tensors
# within the two sign spaces. No square roots of frame norms are necessary.
from fractions import Fraction as Fr

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def matvec(M,a):
    return [dot(row,a) for row in M]

def transpose(M):
    return list(zip(*M))

def product(M,N):
    return transpose([matvec(M,b) for b in transpose(N)])

def conjugate(M,A):
    return product(product(M,A),M)

def det(M):
    M=[row[:] for row in M]
    z=1
    for i in range(len(M)):
        j=next((j for j in range(i,len(M)) if M[j][i]),None)
        if j is None:
            return 0
        if i!=j:
            M[i],M[j]=M[j],M[i]
            z=-z
        pivot=M[i][i]
        z*=pivot
        for j in range(i+1,len(M)):
            c=Fr(M[j][i],pivot)
            M[j]=[a-c*b for a,b in zip(M[j],M[i])]
    return z

def frame(vectors):
    out=[]
    for a in vectors:
        for b in out:
            c=Fr(dot(a,b),dot(b,b))
            a=[x-c*y for x,y in zip(a,b)]
        if any(a):
            out.append(a)
    return out

def tensor_test(d,f,gates):
    I=[[int(i==j) for j in range(4)] for i in range(4)]
    H=[I[j] for j in (0,2,1,3)]
    kappa=2*d*d
    y=8/kappa
    Q=[0,-d,d,0]
    use=frame(gates+I)
    neg,pos=use[:2],use[2:]
    U=[[I[i][j]-2*sum(Fr(v[i]*v[j],dot(v,v)) for v in neg)
        for j in range(4)] for i in range(4)]
    H2=conjugate(U,H)
    raw=[(I[0][i]+U[i][1])/f for i in range(4)]
    a=Lsum=0
    shifts=[]
    tensors=[]
    for basis,sign in ((pos,1),(neg,-1)):
        V=[Fr(1,f),Fr(sign,f),0,0]
        def inner(u,v):
            return sum(Fr(dot(w,u)*dot(w,v),dot(w,w)) for w in basis)
        x,z,p=inner(Q,Q),inner(V,V),inner(Q,V)
        h,b=1+x,1-z
        D=h*b+p*p
        Lsum+=D*(h+b)/(h*(h*D-b))
        shifts.append(p/h)
        a+=x*x/h
        for k,v in enumerate(basis):
            for w in basis[:k+1]:
                tensors.append([[v[i]*w[j]+w[i]*v[j] for j in range(4)] for i in range(4)])
    psi=a+(shifts[0]-shifts[1])**2/Lsum
    trial=[]
    coeff=[]
    for X in tensors:
        Y=conjugate(H,X)
        Z=conjugate(H2,X)
        M=[[(2+y)*X[i][j]-Y[i][j]-Z[i][j] for j in range(4)] for i in range(4)]
        score=matvec(X,raw)
        proj=[(u+v)/2 for u,v in zip(score,matvec(H,score))]
        coeff.append(dot(Q,matvec(X,Q)))
        trial.append([sum(dot(r,s) for r,s in zip(M,T))/y-dot(proj,matvec(T,raw)) for T in tensors])
    aug=[[v+coeff[i]*coeff[j]/kappa for j,v in enumerate(row)] for i,row in enumerate(trial)]
    t,a=det(trial),det(aug)
    if not (a>0 and t==a*(1-psi/kappa)):
        raise ValueError("tensor and scalar criteria disagree")
    return int(t<0)

pairs=[
    ([16,-9,-7,0],[0,0,0,1]),
    ([16,-9,-7,0],[1,0,0,1000]),
    ([2,-7,3,1],[4,2,-1,1]),
    ([1,3,2,2],[0,1,5,-3]),
    ([-1,1,2,-4],[5,2,-3,0])
]
trials=[(Fr(4,3),Fr(13,10)),(Fr(3,2),Fr(13,10)),
        (Fr(2),Fr(12481,10000)),(Fr(2),Fr(5,4)),(Fr(4),Fr(5,4))]
negative=sum(tensor_test(d,f,list(pair)) for d,f in trials for pair in pairs)
if negative!=2:
    raise ValueError("expected two negative trial determinants")
print("25 direct rational tensor determinant identities verified, negative tests",negative)
