"""Exact massive spin-two checks at m=1, using rational boosts."""
from fractions import Fraction as F
from itertools import product
from random import Random

I = range(4)
J = range(3)
s = (1,-1,-1,-1)
basis = (
    ((1,0,0),(0,-1,0),(0,0,0)),
    ((1,0,0),(0,1,0),(0,0,-2)),
    ((0,1,0),(1,0,0),(0,0,0)),
    ((0,0,1),(0,0,0),(1,0,0)),
    ((0,0,0),(0,0,1),(0,1,0)),
)
norm = (2,6,2,2,2)
N = (1,0,0,1)


def lower(x):
    return [a*b for a,b in zip(s,x)]


def square(x):
    return sum(a*b for a,b in zip(x,lower(x)))


def shell(t):
    v = [F(i,8) for i in t]
    d = sum(a*a for a in v)
    p = [(1+d)/(1-d)]+[2*a/(1-d) for a in v]
    assert p[0]>0 and square(p)==1
    eps = [[p[i+1]]+[-int(j==i)-p[i+1]*p[j+1]/(1+p[0])
                     for j in J] for i in J]
    out = []
    for b in basis:
        X = [[sum(b[i][j]*eps[i][mu]*eps[j][nu] for i,j in product(J,J))
              for nu in I] for mu in I]
        assert all(sum(p[i]*X[i][j] for i in I)==0 for j in I)
        assert sum(s[i]*X[i][i] for i in I)==0
        out.append(X)
    pi = [[lower(p)[i]*lower(p)[j]-s[i]*int(i==j) for j in I] for i in I]
    for i,j,k,l in product(I, repeat=4):
        projector = (pi[i][k]*pi[j][l]+pi[i][l]*pi[j][k])/2-pi[i][j]*pi[k][l]/3
        assert sum(X[i][j]*X[k][l]/z for z,X in zip(norm,out))==projector
    return p,out


def pair(p,X,q,Y):
    P = [a+b for a,b in zip(p,q)]
    r = lower(P)
    d = lower([b-a for a,b in zip(p,q)])
    M = [sum(P[a]*s[b]*(X[i][b]*Y[a][b]-Y[i][b]*X[a][b])
             for a,b in product(I,I)) for i in I]
    c = sum(s[i]*s[j]*X[i][j]*Y[i][j] for i,j in product(I,I))
    R = [[c*d[i]*d[j]/2+M[i]*d[j]+M[j]*d[i] for j in I] for i in I]
    z = -square(P)
    D = [[(r[i]*r[j]+s[i]*z*int(i==j)) for j in I] for i in I]
    for tensor in (R,D):
        assert all(sum(P[i]*tensor[i][j] for i in I)==0 for j in I)
        assert all(tensor[i][j]==tensor[j][i] for i,j in product(I,I))
    B = [[R[i][j]+2*c*D[i][j] for j in I] for i in I]
    tr = sum(s[i]*B[i][i] for i in I)
    for j in (0,1,4):
        Q = sum((1+z/4)**k for k in range(j))/F(12)
        out = sum(s[i]*(B[i][i]+D[i][i]*Q*tr) for i in I)
        assert out==(1+z/4)**j*tr
    return R,tr


def run():
    shells = [shell(t) for t in ((0,0,0),(0,0,3),(3,-2,1),(-2,-1,4))]
    for p,pol in shells:
        for i,X in enumerate(pol):
            for j,Y in enumerate(pol):
                c = norm[i]*int(i==j)
                R,_ = pair(p,X,[-x for x in p],Y)
                assert R[0]==[2*p[0]*x*c for x in lower(p)]
                clock = p[0]-p[-1]
                nn = sum(N[a]*R[a][b]*N[b] for a,b in product(I,I))
                assert nn/(2*clock)==clock*c
                R,tr = pair(p,X,p,Y)
                assert all(x==0 for row in R for x in row)
                assert tr==-24*c
    rng = Random(0x447)
    for _ in range(80):
        p,X = rng.choice(shells)
        q,Y = rng.choice(shells)
        t = rng.choice((-1,1))
        pair(p,rng.choice(X),[t*x for x in q],rng.choice(Y))
    print("4 projectors, 100 charge and null kernels, 100 threshold kernels, "
          "80 signed pairs passed")


if __name__=="__main__":
    run()
