"""Exact fractional harmonic endpoints and singular-weight identities."""
from fractions import Fraction as Q


# Local copy for isolated execution. The original helpers are in cubic_action_check.py.
def tr(A):
    return list(zip(*A))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mv(A,x):
    return [dot(a,x) for a in A]


def mm(A,B):
    return [[dot(a,b) for b in tr(B)] for a in A]


def solve(A,b):
    M=[list(a)+[c] for a,c in zip(A,b)]
    n=len(M)
    for i in range(n):
        p=M[i][i]
        M[i]=[v/p for v in M[i]]
        for j in range(n):
            if j!=i:
                M[j]=[a-M[j][i]*x for a,x in zip(M[j],M[i])]
    return [a[-1] for a in M]


def endpoint(n,k,c,alpha,gamma):
    r=1-k*c
    A=[]
    for j in range(n):
        A.append([Q((i==j+1)-(i==j)) for i in range(1,n)]+[k*(i==j) for i in range(n)])
    for j in range(n):
        A.append([-c*(i==j) for i in range(1,n)]+[Q(i==j) for i in range(n)])
    den=sum(r**(2*j) for j in range(n))*(1+k*k)
    J=[r**(n-1-j)*(gamma-r**n*alpha)/den for j in range(n)]
    g=[-k*f for f in J]
    y=[alpha]
    for j in range(n):
        y.append(r*y[-1]+J[j]-k*g[j])
    assert y[-1]==gamma
    v=[g[j]+c*y[j] for j in range(n)]
    h=[Q(0)]*(2*n)
    h[0]=-alpha
    h[n-1]=gamma
    h[n]=-c*alpha
    z=y[1:-1]+v
    assert [a+b for a,b in zip(mv(A,z),h)]==J+g
    assert not any(mv(tr(A),J+g))
    assert dot(J,J)+dot(g,g)==(gamma-r**n*alpha)**2/den
    for t in range(n+1):
        a=Q(n-t,n) if r==1 else (r**(t-n)-r**(n-t))/(r**(-n)-r**n)
        b=Q(t,n) if r==1 else (r**(-t)-r**t)/(r**(-n)-r**n)
        assert y[t]==a*alpha+b*gamma
    badv=[g[j] for j in range(n)]
    return int(v!=badv)

def hardy(n,r):
    y=[0]+[Q((j%5)-2,j+1) for j in range(1,n)]+[0]
    dy2=sum((y[j+1]-y[j])**2 for j in range(n))
    e=sum((y[j+1]-r*y[j])**2 for j in range(n))
    assert e==r*dy2+(1-r)**2*dot(y,y)
    w=sum((y[j]/(1+min(j,n-j)))**2 for j in range(1,n))
    assert w<=8*dy2
    return e!=dy2

if __name__=='__main__':
    # Rational k = 2p/(n(1-p²)), c = (1/32) 2p/(1+p²)
    # exactly realizes c=(1/32) k / sqrt(k²+n^{-2}).
    testing=[]
    for n in range(2,10):
        for p in (Q(0),Q(1,7),Q(1,3),Q(3,5),Q(4,5)):
            k=2*p/(n*(1-p*p))
            c=2*p/(32*(1+p*p))
            assert c*c*(k*k+Q(1,n*n))==k*k/1024
            for a,b in [(Q(1),Q(0)),(Q(0),Q(1)),(Q(-3,5),Q(4,7))]:
                testing.append(endpoint(n,k,c,a,b))
    print('fractional endpoints and failed temporal simplifications',len(testing),sum(testing))
    testing=[hardy(n,Q(r,32)) for n in range(2,35) for r in range(16,33)]
    print('weighted energy identities and false unweighted equalities',len(testing),sum(testing))
