"""Exact local tests for the cubic Bianchi differential.

Uses rational rotations in SO(3) with their adjoint action on so(3)
and on su(3) = so(3) plus i times the traceless symmetric tensors.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations


def mul(A,B):
    bt=list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in A]


def scale(n,A):
    return [[n*x for x in row] for row in A]


def add(A,B):
    return [[x+y for x,y in zip(row,col)] for row,col in zip(A,B)]


def tr(A):
    return list(map(list,zip(*A)))


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def zeros(n):
    return [[0]*n for _ in range(n)]


def comm(A,B):
    return add(mul(A,B),scale(-1,mul(B,A)))


def sg(perm):
    return (-1)**sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])


def cross(v):
    x,y,z=v
    return [[0,-z,y],[z,0,-x],[-y,x,0]]


def quat(e):
    M=zeros(4)
    M[e+1][0]=1
    M[0][e+1]=-1
    for j,row in enumerate(cross(eye(3)[e])):
        M[j+1][1:]=row
    return M


def rank(M):
    M=[list(map(Q,row)) for row in M]
    n=len(M)
    i=0
    for j in range(n):
        k=next((k for k in range(i,n) if M[k][j]),None)
        if k is None: continue
        M[i],M[k]=M[k],M[i]
        p=M[i][j]
        for k in range(i+1,n):
            if not M[k][j]: continue
            c=M[k][j]/p
            for z in range(j,n): M[k][z]-=c*M[i][z]
        i+=1
    return i


def action(R,n,derivative=False):
    mats=[cross(x) for x in eye(3)]
    if n==8:
        for i,j in combinations(range(3),2):
            S=zeros(3)
            S[i][j]=S[j][i]=1
            mats.append(S)
        for i in (0,1):
            S=zeros(3)
            S[i][i]=1
            S[2][2]=-1
            mats.append(S)
    actions=[]
    for i,A in enumerate(mats):
        B=comm(R,A) if derivative else mul(mul(R,A),tr(R))
        if i<3:
            assert tr(B)==scale(-1,B)
            v=[B[2][1],B[0][2],B[1][0]]+[0]*(n-3)
        else:
            assert tr(B)==B and sum(B[j][j] for j in range(3))==0
            v=[0]*3+[B[0][1],B[0][2],B[1][2],B[0][0],B[1][1]]
        actions.append(v)
    return tr(actions)


def kron(A,B):
    n,m=len(A),len(B)
    return [[A[i][j]*B[k][l] for j in range(n) for l in range(m)]
            for i in range(n) for k in range(m)]


def principal(n):
    L=[action(cross(e),n,True) for e in eye(3)]
    A=zeros(4*n)
    C=zeros(n)
    for i in range(3):
        assert comm(L[i],L[(i+1)%3])==L[(i+2)%3]
        assert mul(quat(i),quat((i+1)%3))==quat((i+2)%3)
        C=add(C,mul(L[i],L[i]))
        A=add(A,kron(quat(i),L[i]))
    assert mul(A,A)==add(A,scale(-1,kron(eye(4),C)))
    assert rank(A)==4*n
    return 4*n


def dual(i,j):
    if i==j:return [0]*3
    k,l=[s for s in range(4) if s not in (i,j)]
    return [sg([i,j,k,l])*quat(a)[k][l] for a in range(3)]


def links(h,i,e,flat):
    if h==i: return eye(3)
    v=dual(h,i)
    if flat:v=[0,0,sum(v)]
    # Euclidean Cayley rotation for the rational skew generator.
    A=scale(Q(e),cross(v))
    B=mul(A,A)
    n=sum(t*t for t in v)*e*e
    R=add(eye(3),scale(2/(1+n),add(A,B)))
    assert mul(R,tr(R))==eye(3)
    return R


def local(n,e,flat=False):
    U=lambda h,i:links(h,i,e,flat)
    F=lambda i,j:mul(U(i,j),tr(U(j,i)))
    def up(i,j,k):
        # A generic connection at the opposite cube vertex need not
        # commute. Use the same terminal link for each chosen path.
        def next_link(i,j,k):
            return mul(U(min(i,j),k),U(max(i,j),k))
        l=mul(U(i,j),next_link(i,j,k))
        r=mul(U(i,k),next_link(i,k,j))
        return mul(l,tr(r))
    M=[]
    for i,j,k in combinations(range(4),3):
        A,B,C=up(i,j,k),up(j,i,k),up(k,i,j)
        assert mul(mul(A,F(i,k)),C)==mul(mul(F(i,j),B),F(j,k))
        Ad=lambda T:action(T,n)
        delta=lambda T:add(eye(n),scale(-1,Ad(T)))
        row=[zeros(n) for _ in range(4)]
        row[i]=delta(A)
        row[j]=scale(-1,mul(Ad(F(i,j)),delta(B)))
        row[k]=mul(Ad(mul(A,F(i,k))),delta(C))
        M.extend([[z for M0 in row for z in M0[l]] for l in range(n)])
    return rank(M)


def paths():
    def inv(path):return [(edge,-sign) for edge,sign in path[::-1]]
    def reduce(path):
        out=[]
        for e,s in path:
            if out and out[-1]==(e,-s):out.pop()
            else:out.append((e,s))
        return out
    def path(dirs,base=0):
        out=[]
        for d in dirs:
            out.append(((base,d),1))
            base|=1<<d
        return out
    def face(i,j,base=0):
        return path((i,j),base)+inv(path((j,i),base))
    def G(i,j,k):
        return path([i])+face(j,k,1<<i)+inv(path([i]))
    count=0
    for i,j,k in permutations(range(4),3):
        lhs=G(i,j,k)+face(i,k)+G(k,i,j)
        rhs=face(i,j)+G(j,i,k)+face(j,k)
        expected=path([i,j,k])+inv(path([k,j,i]))
        assert reduce(lhs)==reduce(rhs)==reduce(expected)
        assert reduce(face(i,k)+G(i,j,k)+G(k,i,j))!=expected
        count+=1
    return count


if __name__=="__main__":
    print("free-word products, wrong-order negatives",paths())
    for d in (3,8):
        print("Lie dimension and linearized rank",d,principal(d))
        ranks=[local(d,Q(1,k)) for k in (2,3,5)]
        flat=local(d,Q(1,5),True)
        assert all(r==4*d for r in ranks) and flat<4*d
        print("exact nonlinear ranks, commuting rank",ranks,flat)
