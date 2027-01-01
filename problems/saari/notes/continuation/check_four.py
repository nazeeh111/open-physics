"""Exact Taylor and Gram checks for shape-turns.md and four-derivatives.md.

Use coordinates (x, sqrt(495) y, z) to keep all operations rational.
Taylor coefficients, derivatives and all sign checks use fractions.
"""
from fractions import Fraction as R
from itertools import combinations
from math import factorial


def dot(x, y):
    return x[0]*y[0]+495*x[1]*y[1]+x[2]*y[2]


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def center(xs, m):
    c = [sum(w*x[k] for w,x in zip(m,xs))/sum(m) for k in range(3)]
    return [minus(x,c) for x in xs]


def product(A, B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]


def transpose(A):
    return list(map(list,zip(*A)))


def add(*terms):
    return [[sum(c*A[i][j] for c,A in terms) for j in range(3)] for i in range(3)]


def gram(X,Y):
    return [[dot(x,y) for y in Y] for x in X]


def check_matrix(q,s,r,m):
    # In unweighted coordinates the commutator [A,Q] becomes LQ-QL^T.
    def force(d):
        L = [[R(0)]*3 for _ in m]
        for (i,j),length in r.items():
            b = R(1,length**3)
            u = s[i,j]
            if d==1:
                b *= -R(3,2)*u[1]/u[0]
            if d==2:
                b *= R(15,4)*(u[1]/u[0])**2-3*u[2]/u[0]
            for a,c in ((i,j),(j,i)):
                L[a][a] += m[c]*b
                L[a][c] -= m[c]*b
        return L
    def bracket(A,B,sign=1):
        return add((1,product(A,B)),(sign,product(B,transpose(A))))
    I=[add(*[(factorial(k),gram(q[j],q[k-j])) for j in range(k+1)])
       for k in range(5)]
    Q,E,F = I[:3]
    P = gram(q[0],q[1])
    S = add((R(1,2),P),(-R(1,2),transpose(P)))
    L,L1,L2 = map(force,range(3))
    assert E == add((1,P),(1,transpose(P)))
    assert F == add((2,gram(q[1],q[1])),(-1,bracket(L,Q)))
    assert I[3]==add((-2,bracket(L,S,-1)),(-2,bracket(L,E)),(-1,bracket(L1,Q)))
    assert I[4]==add((-1,bracket(L,bracket(L,Q,-1),-1)),
                     (-2,bracket(L1,S,-1)),(-2,bracket(L,F)),
                     (-3,bracket(L1,E)),(-1,bracket(L2,Q)))


def taylor(m,velocity):
    initial = [(0,0,0),(2,0,0),(-R(9,4),R(1,4),0)]
    r = dict(zip(combinations(range(3),2),(2,6,7)))
    q = [center(row,m) for row in [initial,velocity]]
    s,g,h = [{e:[] for e in r} for _ in range(3)]
    for n in range(7):
        force = [[R(0)]*3 for _ in m]
        for (i,j),length in r.items():
            a,b,c = s[i,j],g[i,j],h[i,j]
            x = [minus(row[i],row[j]) for row in q]
            a.append(sum(dot(x[k],x[n-k]) for k in range(n+1)))
            assert a[0]==length**2
            # b=s^(-1/2), c=s^(-3/2), 2b'=-s' c, s c=b.
            b.append(-sum(k*a[k]*c[n-k] for k in range(1,n+1))/(2*n)
                     if n else R(1,length))
            c.append((b[n]-sum(a[k]*c[n-k] for k in range(1,n+1)))/a[0])
            for j0 in range(3):
                f=sum(x[k][j0]*c[n-k] for k in range(n+1))
                force[i][j0]-=m[j]*f
                force[j][j0]+=m[i]*f
        q.append([tuple(x/((n+1)*(n+2)) for x in v) for v in force])
    check_matrix(q,s,r,m)
    return r,s,g


def special(tilt):
    m = [R(u,13849) for u in [94068,16464,32928]]
    t=R(0)
    if tilt:
        m = [R(8859365847,1103765300),R(406839846,1379706625),R(2608142502,275941325)]
        t=R(1,100)
    v = [(0,0,0),(0,2*t,2),(-495*t/4,-9*t/4,-1)]
    assert min(m)>0
    r,s,g=taylor(m,v)
    ds = lambda e,j: factorial(j)*s[e][j]
    assert all(ds(e,n)==0 for e in r for n in (1,2))
    if not tilt:
        assert all(ds(e,n)==0 for e in r for n in (1,3,5))
        assert any(ds(e,4)!=0 for e in r)
        print("Normal velocities, fourth derivatives",*[str(ds(e,4)) for e in r])
        return
    w={(i,j):m[i]*m[j] for i,j in r}
    e0=next(e for e in r if ds(e,3))
    c=ds(e0,4)/ds(e0,3)
    assert all(ds(e,4)==c*ds(e,3) for e in r)
    H=-R(3,2)*sum(w[e]*ds(e,3)**2/r[e]**5 for e in r)
    assert H<0
    tr=lambda n:sum(w[e]*ds(e,n)/r[e]**3 for e in r)
    U=lambda n:sum(w[e]*factorial(n)*g[e][n] for e in r)
    # Q^(6) has an extra c Q^(5) before imposing constant U.
    assert tr(6)-c*tr(5)==-H
    assert 2*U(5)==-tr(5)
    assert 2*U(6)+tr(6)==-10*H
    assert 2*(U(6)-c*U(5))==-9*H>0
    print("Tilted velocities, nonzero coefficient ratios",
          (tr(6)-c*tr(5))/(-H),(2*U(6)+tr(6))/(-H))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    special(False)
    special(True)
    for n in range(1,19):
        m=[R(1+(i+n)**2,2+n) for i in range(3)]
        v=[tuple(R((i+2*n)**(k+1)%37-15,13) for k in range(3)) for i in range(3)]
        taylor(m,v)
    assert R(13,8)+2+R(9,2)+R(11,32)*R(61,2)==R(1191,64)<19
    print("PASS both examples and 20 exact tests of the four matrix derivatives")


if __name__=="__main__":
    main()
