"""Exact component and spin tests for infrared-density, Section 5."""
from fractions import Fraction as Q
from itertools import product, permutations
from random import Random


axis = tuple(range(4))
space = (1,2,3)
metric = (1,-1,-1,-1)
eta = lambda i,j: metric[i] if i==j else 0
rng = Random(0x350125)


def sym():
    m = [[0]*4 for _ in axis]
    for i in space:
        for j in range(i,4):
            m[j][i] = m[i][j] = Q(rng.randrange(-6,7))
    m[3][3] = -m[1][1]-m[2][2]
    return m


def Wfun(f,r):
    extra = [sym() for _ in axis]
    def W(i,j,k):
        if not j or not k:
            return -2*f[i][j+k]/r
        return extra[i][j][k]
    return W


def action(i,j,f,idx):
    # The infinitesimal covector rule.
    out=0
    for a,k in enumerate(idx):
        def rem(n):
            return f(*idx[:a],n,*idx[a+1:])
        out += eta(i,k)*rem(j)-eta(j,k)*rem(i)
    return out


def sample(k):
    f,df = sym(),sym()
    r = Q(k+1,k+2)
    W = Wfun(f,r)
    DW = Wfun([[df[i][j]-f[i][j] for j in axis] for i in axis],r)
    CF = Wfun([[df[i][j]-4*f[i][j] for j in axis] for i in axis],r)
    U = lambda i,j,l: W(i,j,l)-W(j,i,l)
    DU = lambda i,j,l: DW(i,j,l)-DW(j,i,l)
    v = [sum(metric[i]*U(i,j,i) for i in axis) for j in axis]
    assert not v[0]
    def X(a,b,j):
        # X_{ab0j}; the last two slots are symmetric.
        lw = sum(metric[i]*action(a,i,W,(b,i,j)) for i in axis)
        return (-2*CF(a,b,j)-2*DW(b,a,j)-2*lw)/r
    for a,b in product(axis,repeat=2):
        assert r*r*X(a,b,0)==8*(df[a][b]-5*f[a][b])
        assert U(a,b,0)==0
        for j in axis:
            expect = -2*(DU(a,b,j)-4*U(a,b,j))-2*(eta(j,a)*v[b]-eta(j,b)*v[a])
            assert r*(X(j,a,b)-X(j,b,a))==expect
            assert U(a,b,j)+U(b,j,a)+U(j,a,b)==0
    for i in space:
        assert (X(0,0,i)*2+X(0,i,0)+X(i,0,0))*r == -4*v[i]
    M = lambda i,j: U(0,i,j)
    def N(i,j):
        a,b = i%3+1, (i+1)%3+1
        return U(a,b,j)+Q(1,2)*(int(a==j)*v[b]-int(b==j)*v[a])
    for i,j in product(space,repeat=2):
        assert N(i,j)==N(j,i)
        assert M(i,j)==M(j,i)
        assert M(i,j)==W(0,i,j)+2*W(i,0,j)+6*f[i][j]/r
    assert not sum(M(i,i) for i in space)
    assert not sum(N(i,i) for i in space)
    for sign in (-1,1):
        val=U(0,2,0)+sign*U(0,2,1)+sign*U(1,2,0)+U(1,2,1)
        assert val==sign*M(2,1)+N(3,1)-v[2]/2
    return sum(i*i for i in v)>0


def span(n,m,low):
    # Integer SL(2) ladder operators in non-normalized monomial bases.
    width=(n+1)*(m+1)
    basis={}
    queue=[[int(a==0 and b==(m if low else 0))
            for a,b in product(range(n+1),range(m+1))]]
    while queue:
        v=queue.pop()
        for i,b0 in basis.items():
            v=[x-v[i]*y for x,y in zip(v,b0)]
        if not any(v):
            continue
        ix=next(i for i,v0 in enumerate(v) if v0)
        v=[Q(val)/v[ix] for val in v]
        basis[ix]=v
        up=[0]*width
        down=[0]*width
        for i,u in enumerate(v):
            a,b=divmod(i,m+1)
            if a:
                up[i-m-1]+=a*u
            if b:
                up[i-1]+=b*u
            if a<n:
                down[i+m+1]+=(n-a)*u
            if b<m:
                down[i+1]+=(m-b)*u
        queue.extend([up,down])
    return len(basis)


if __name__ == '__main__':
    n=48
    assert sum(sample(i) for i in range(n))>n//2
    for j,k in product(range(6),repeat=2):
        assert span(j,k,True)==(j+1)*(k+1)
        assert span(j,k,False)==j+k+1
    print("48 exact rest tensors, 36 cyclic spin spans and 36 wrong-sign controls passed")

