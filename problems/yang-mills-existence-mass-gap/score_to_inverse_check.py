"""Exact longitudinal inverse with white correction, including weights at both ends."""
from fractions import Fraction as F


# Local copy for isolated execution. The original helpers are in harmonic_final_inverse_check.py.
def tr(A):
    return list(zip(*A))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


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


def I(n):
    return [[F(i==j) for j in range(n)] for i in range(n)]


def scaled(x,s):
    return [[s*v for v in row] for row in x]


def plus(x,y):
    return [[a+b for a,b in zip(u,v)] for u,v in zip(x,y)]


def direct(M):
    return [list(row) for row in tr([solve(M,b) for b in I(len(M))])]


def zeros(r,c):
    return [[F(0) for j in range(c)] for i in range(r)]

def block(a,b):
    return [list(x)+list(y) for x,y in zip(a,b)]

def test(n,k,c):
    m=n-1
    r=1-c*k
    z=1+k*k
    R=[[F(t==j) for j in range(1,n)] for t in range(n)]
    D=[[F((t+1==j)-(t==j)) for j in range(1,n)] for t in range(n)]
    J=block(D,scaled(I(n),k))
    A=J+block(scaled(R,-c),I(n))
    G=direct(mm(tr(A),A))
    J0=plus(D,scaled(R,1-r))
    Dy=plus(scaled(mm(tr(D),D),r),scaled(I(m),(1-r)**2))
    assert mm(tr(J0),J0)==Dy
    Wy=scaled(direct(Dy),z)
    U=I(m)+plus(scaled(R,c),scaled(J0,-k/z))
    white=block(zeros(m,m),zeros(m,n))+block(zeros(n,m),scaled(I(n),1/z))
    wrong=mm(mm(U,Wy),tr(U))
    assert G==plus(wrong,white)
    t=list(range(1,n))+list(range(n))
    W=[[F(i==j,1+min(t[i],n-t[i])) for j in range(len(t))] for i in range(len(t))]
    count=0
    constraints=[J,W]
    for Q in constraints:
        K=mm(G,tr(Q))
        for S in constraints:
            lhs=mm(tr(mm(A,mm(G,tr(S)))),mm(A,K))
            assert lhs==mm(S,K)
            ts=t if S==W else list(range(n))
            tq=t if Q==W else list(range(n))
            for i,a in enumerate(ts):
                for j,b in enumerate(tq):
                    if a<=n//4 and b>=n-n//4:
                        assert n*abs(lhs[i][j])<=4
                        count+=1
    return count,wrong!=G

if __name__=='__main__':
    items=[test(n,k,c) for n in (4,6,8,9) for k,c in
           ((F(0),F(0)), (F(1,100),F(1,100)), (F(1,4),F(1,8)),(F(2),F(1,4)))]
    print('inverse, mixed weighted entries and omitted white errors',len(items),*[sum(t) for t in zip(*items)])
    # Powers in thousandths of a beta exponent.
    S,n,N,T,A=420,498,504,550,450
    assert 4*N-6*S==-N and n+N==1002
    assert S<=2*n-N and A-S==30 and A<n<T
    print('exact exponent identities passed')
