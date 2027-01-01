"""Prove ranks of the physical inertia derivative map at rational states.

Uses the full variational equations and rational initial lengths, so the
entire calculation can be reduced modulo a prime. A positive rank witness
is exact. One bad reduction cannot prove a real rank deficiency.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
import argparse


def initial(n):
    # N-2 positions on a line and two points on the unit circle normal to it.
    P = [(Q(i*i-1, 2*i),0,0) for i in range(1,n-1)]
    P += [(0,1,0), (0,Q(7,25),Q(24,25))]
    V = [(0,0,0)]+[tuple(Q(((i+7)**(j+3))%97-48, 13)
                           for j in range(3)) for i in range(1,n)]
    return P,V


def rank_mod(rows, p):
    a = [list(row) for row in rows]
    head = 0
    for k in range(len(a[0])):
        i = next((j for j in range(head,len(a)) if a[j][k]), None)
        if i is None:
            continue
        a[i], a[head] = a[head], a[i]
        f = pow(a[head][k],-1,p)
        for j in range(head+1,len(a)):
            z = f*a[j][k]%p
            if z:
                for l in range(k,len(a[j])):
                    a[j][l] = (a[j][l]-z*a[head][l])%p
        head += 1
        if head == len(a):
            break
    return head


def check(m, p):
    n = len(m)
    D = 7*n-9
    C = 7*n-6
    fixed = 6*n-6
    assert n >= 4 and min(m)>0 and p>2*D
    assert all(p%a for a in range(2,isqrt(p)+1))
    points, vel = initial(n)

    def num(q):
        t = Q(q)
        return t.numerator*pow(t.denominator,-1,p)%p

    # Each positive square root is found in Q before reducing modulo p.
    roots = {}
    for i,j in combinations(range(n),2):
        s = sum(Q(a-b)**2 for a,b in zip(points[i],points[j]))
        r = Q(isqrt(s.numerator),isqrt(s.denominator))
        assert r*r == s and r>0 and num(r)
        roots[i,j] = num(r)

    m = list(map(num, m))
    M = sum(m)%p
    im = pow(M,-1,p)
    Qs = [[[num(x) for x in row] for row in data] for data in (points,vel)]
    # Jacobian block per body, each row differential in relative initial data.
    W = [[[[int(i>0 and c==3*(i-1)+a+3*(n-1)*k) for c in range(C)]
           for a in range(3)] for i in range(n)] for k in (0,1)]
    hist = {e:([],[],[],[],[],[]) for e in roots}
    for k in range(D-2):
        acc = [[0]*3 for _ in range(n)]
        var = [[[0]*C for _ in range(3)] for _ in range(n)]
        for (i,j), r in roots.items():
            dx,s,h,g,H,dw = hist[i,j]
            dx.append([(a-b)%p for a,b in zip(Qs[k][i],Qs[k][j])])
            dw.append([[(u-v)%p for u,v in zip(a,b)] for a,b in zip(W[k][i],W[k][j])])
            s.append(sum(dx[l][a]*dx[k-l][a] for l in range(k+1) for a in range(3))%p)
            if k == 0:
                assert s[0] == r*r%p
            # For b=s^(-d/2) use 2s b'=-d s' b.
            for b,d in ((h,3),(g,5)):
                b.append(pow(r,-d,p) if k == 0 else
                         sum(((2-d)*l-2*k)*s[l]*b[k-l] for l in range(1,k+1))*
                         pow(2*k*s[0],-1,p)%p)
            matrix = [[0]*3 for _ in range(3)]
            for a in range(3):
                y = sum(h[l]*dx[k-l][a] for l in range(k+1))%p
                acc[i][a] -= m[j]*y
                acc[j][a] += m[i]*y
                var[i][a][fixed+j] -= y
                var[j][a][fixed+i] += y
                for b in range(a+1):
                    z = sum(g[l]*dx[u][a]*dx[k-l-u][b]
                            for l in range(k+1) for u in range(k-l+1))
                    matrix[a][b] = matrix[b][a] = (int(a==b)*h[k]-3*z)%p
            H.append(matrix)
            for a in range(3):
                # Differential of x/|x|^3 convolved with the edge variation.
                temp = [0]*C
                for l in range(k+1):
                    for weight, row in zip(H[l][a], dw[k-l]):
                        if weight:
                            temp = [u+weight*v for u,v in zip(temp,row)]
                for c,z in enumerate(temp):
                    var[i][a][c] -= m[j]*z
                    var[j][a][c] += m[i]*z
        h2 = pow((k+1)*(k+2),-1,p)
        Qs.append([[x*h2%p for x in row] for row in acc])
        W.append([[[x*h2%p for x in row] for row in data] for data in var])
    # Direct variation of barycentric inertia. The mean displacement
    # term drops out against the centered positions at every Taylor order.
    rows = [[0]*C for _ in range(D)]
    centered = [[[0]*3 for _ in range(n)] for _ in range(D)]
    for k in range(D):
        for a in range(3):
            mean = sum(m[i]*Qs[k][i][a] for i in range(n))*im%p
            for i in range(n):
                centered[k][i][a] = (Qs[k][i][a]-mean)%p
                u = 2*m[i]*centered[k][i][a]%p
                for l in range(D-k):
                    rows[l+k] = [(x+u*y)%p for x,y in zip(rows[l+k],W[l][i][a])]
    # At varying masses, include the direct mass derivative of I.
    for order in range(D):
        for i in range(n):
            extra = sum(centered[k][i][a]*centered[order-k][i][a]
                        for k in range(order+1) for a in range(3))
            rows[order][fixed+i] = (rows[order][fixed+i]+extra)%p
    # All three infinitesimal rotations must give zero observations.
    for a in range(3):
        z = []
        for data in Qs[:2]:
            for x in data[1:]:
                v = [0]*3
                v[(a+1)%3] = -x[(a+2)%3]
                v[(a+2)%3] = x[(a+1)%3]
                z.extend(v)
        z.extend([0]*n)
        assert len(z)==C
        assert all(sum(u*v for u,v in zip(row,z))%p == 0 for row in rows)
    known = rank_mod([r[:fixed] for r in rows[:D-n]],p)
    prescribed = rank_mod([r[:fixed]+[(x-r[fixed])%p for x in r[fixed+1:]]
                           for r in rows[:-1]],p)
    unknown = rank_mod(rows,p)
    print("N",n,"prime",p,"ranks",known,prescribed,unknown,
          "rotation kernel checked",flush=True)
    assert (known,prescribed,unknown) == (D-n,D-1,D)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime",type=int,default=1000003)
    parser.add_argument("mass",nargs="*",type=Q)
    args = parser.parse_args()
    for m in ([args.mass] if args.mass else
              [[1]*n for n in range(4,9)]+[[1,2,3,5,7,11]]):
        check(m,args.prime)
