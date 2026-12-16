"""Rational scalar predictions and unequal marginals in the two-projection bound."""
from fractions import Fraction as Q
from itertools import product


def dot(p, x, y):
    return sum(a*b*c for a,b,c in zip(p,x,y))


def solve(M, b):
    n = len(M)
    A = [row+[b[i]] for i,row in enumerate(M)]
    for j in range(n):
        i = next(i for i in range(j,n) if A[i][j])
        A[i],A[j] = A[j],A[i]
        p = A[j][j]
        A[j] = [x/p for x in A[j]]
        for k in range(n):
            if k != j:
                A[k] = [x-A[k][j]*y for x,y in zip(A[k],A[j])]
    return [row[-1] for row in A]


def matvec(M, x):
    return [sum(a*b for a,b in zip(row,x)) for row in M]


def gauss(stats):
    for d in (7,13,21):
        for l in range(1,d):
            r = Q(l,d)
            beta = r/(1-r*r)
            for m in range(21):
                t = Q(m,20)
                A,C = r+(1-r)*t, 1-(1-r)*t
                var = (1-t)**2+t*t+2*t*(1-t)*r+t*(1-t)/beta
                z = A*A/var
                assert var == A*C/r and z == r*A/C
                assert A/var/(r+z) == 1/(1+r)
                assert r*(1-r)*(1+r)/(C*C) == (A/var)**2/beta
                stats["gaussian"] += 1
            mass = 1/(2*(1+r))
            energy = 1/(1+r)**2
            assert energy == beta*(1/(r+r*r)-1/(r+1))
            assert 1/(1+energy/(2*mass*beta)) == r


def check(seed, stats):
    E = list(product(range(3),range(2),range(2)))
    n = len(E)
    w = [Q((i*i+3*i*seed+seed*seed) % 23 + 1) for i in range(n)]
    p = [x/sum(w) for x in w]
    px = [sum(q for q,e in zip(p,E) if e[0]==x) for x in range(3)]
    py = [sum(q for q,e in zip(p,E) if e[1]==y) for y in range(2)]
    f = [(i*seed+i*i) % 19 for i in range(n)]
    g = [x-sum(a*b for a,b in zip(p,f)) for x in f]
    M = []
    for i,(x,y,_) in enumerate(E):
        M.append([Q(i==j) + p[j] - p[j]/2*(Q(x==a)/px[x]+Q(y==b)/py[y])
                  for j,(a,b,_) in enumerate(E)])
    h = solve(M,g)
    assert matvec(M,h)==g and sum(a*b for a,b in zip(h,p))==0
    # Prediction operator and adjoint are genuinely rectangular.
    P = [[sum(q for e,q in zip(E,p) if e[:2]==(x,y))/px[x] for y in range(2)]
         for x in range(3)]
    Pt = [[P[x][y]*px[x]/py[y] for x in range(3)] for y in range(2)]
    a = [sum(q*z for e,q,z in zip(E,p,g) if e[0]==x)/px[x] for x in range(3)]
    b = [sum(q*z for e,q,z in zip(E,p,g) if e[1]==y)/py[y] for y in range(2)]
    G = [[Q(i==j)+px[j]-sum(P[i][y]*Pt[y][j] for y in range(2))
          for j in range(3)] for i in range(3)]
    c = [u+v for u,v in zip(a,matvec(P,b))]
    m = solve(G,c)
    pred = dot(p,g,g)+dot(py,b,b)+dot(px,m,c)
    assert pred==dot(p,g,h)
    stats["dual"] += 1
    for j in range(5):
        x = [u+j*v for u,v in zip(m,a)]
        out = [u+v for u,v in zip(b,matvec(Pt,x))]
        cost = dot(px,x,x)-dot(py,out,out)+pred-dot(p,g,g)
        diff = cost-2*dot(px,x,a)
        assert diff == j*j*(dot(px,a,a)-dot(py,matvec(Pt,a),matvec(Pt,a))) >= 0
        stats["bellman"] += 1
        stats["strict"] += diff>0
    stats["diagonal_error"] += pred != dot(p,g,g)+dot(px,a,a)+dot(py,b,b)


def main():
    stats = dict(gaussian=0, dual=0, bellman=0, strict=0, diagonal_error=0)
    gauss(stats)
    for i in range(1,25):
        check(i,stats)
    assert stats["strict"] > 0 and stats["diagonal_error"] > 0
    print(stats)


if __name__ == "__main__":
    main()
