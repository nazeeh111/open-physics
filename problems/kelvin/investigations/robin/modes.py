"""Low exponents for the six charts. Exact rational reductions on each ray."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

SITES = (("w24", 5), ("w16", 4), ("w24", 1), ("w6d", 1), ("w24", 3), ("w16", 0))
SIGNS = (0, -1, 1, 1, -1, 0)
PRESSURE = (0, 1, -1, 0, 0, 1)


def dyadic(row):
    return sum(F(float.fromhex(x)) for x in row)


def determinant(a,b,c):
    return sum(a[i]*(b[i-2]*c[i-1] - b[i-1]*c[i-2]) for i in range(3))


def reduce_rows(table):
    """Gauss-Jordan elimination over Q on the first twelve columns."""
    rows = [list(map(F,r)) for r in table]
    pivots = []
    for j in range(12):
        i = len(pivots)
        k = next((k for k in range(i,12) if rows[k][j]), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        v = rows[i] = [a / rows[i][j] for a in rows[i]]
        for k in range(12):
            if k != i:
                rows[k] = [a-rows[k][j]*b for a,b in zip(rows[k], v)]
        pivots.append(j)
    return rows,pivots


def equations(mixed):
    # On a ray with unit direction r, coordinates (x,y) represent x+i sqrt(3)y.
    # The three inward conormals are tau and the normals times sqrt(3) are n.
    rays = [(1,1,1),(1,-1,-1),(-1,-1,1),(-1,1,-1)]
    sectors = list(combinations(range(4),2))
    for k in range(4):
        faces = [i for i,p in enumerate(sectors) if k in p]
        adj = [sum(sectors[f])-k for f in faces]
        z = determinant(rays[k],rays[adj[0]],rays[adj[1]])
        assert abs(z)==4
        orient = F(z,8)
        tau = [(F(1),0),(-F(1,2),orient),(-F(1,2),-orient)]
        sigma = [1 if sectors[f][0]==k else -1 for f in faces]
        n = [(-3*y*g,x*g) for (x,y),g in zip(tau,sigma)]
        u = [-g*SIGNS[f] for f,g in zip(faces,sigma)]
        c = [-F(PRESSURE[f],4) for f in faces]

        def shift(a):
            w = [F(2,3)*sum(t*b for t,b in zip(col,a)) for col in zip(*n)]
            return [x*w[0]+3*y*w[1] for x,y in tau]

        du,dc = shift(u),shift(c)
        block = [[F(0)]*15 for _ in range(3)]
        for j,f in enumerate(faces):
            g,s = sigma[j],-sigma[j]
            block[0][2*f:2*f+2] = [-g*(2 if mixed else 1),g*s]
            for i in (0,1):
                row = block[1+i]
                t = tau[j][i]
                row[2*f:2*f+2] = [g*s*t*(-s if mixed else -2*s),-g*s*t]
                a,b = u[j], c[j]
                h = n[j][i]
                if mixed:
                    # Coefficients in 1, nu, nu^2 of minus the nonlinear term.
                    row[12] += g*2*b*du[j]*t
                    row[13] += g*(2*a*b*h+a*dc[j]*t)
                    row[14] -= g*a*dc[j]*t
                else:
                    row[13] += g*a*du[j]*t
                    row[14] += g*(a*a*h/2-a*du[j]*t)
        yield from block


def basis():
    # nu3 mode. Verify the proposed pure sine direction against every equation
    # and show it is perpendicular to the kernel in the original coordinates.
    a = list(equations(False))
    r,p = reduce_rows(a)
    assert len(p)==9
    e = [0 if i%2==0 else -SIGNS[i//2] for i in range(12)]
    for j in set(range(12))-set(p):
        assert e[j]==sum(e[i]*row[j] for i,row in zip(p,r))
    kappa = None
    for row in a:
        q = sum(x*b for x,b in zip(row,e))
        if q and kappa is None:
            kappa = [b/q for b in row[12:]]
        if q:
            assert all(x*q==b for x,b in zip(kappa,row[12:]))
        else:
            assert not any(row[12:])
    assert kappa is not None
    r,p = reduce_rows(equations(True))
    assert len(p)==12
    return kappa,[row[12:] for row in r]


def constants():
    def radical(k):
        m = 1<<250
        return F(isqrt(k*m*m),m)
    def atan(x):
        # Alternating series at a dyadic point, |x|<.36.
        assert 0<x<F(".36")
        m = 1<<252
        y = x*x
        s = F()
        for i in range(99,-1,-1):
            s = F(((F(1,2*i+1)-s*y)*m)//1,m)
        assert x**201 < F(1,1<<250)
        return x*s
    pi = 16*atan(F(1,5))-4*atan(F(1,239))
    theta = pi/2 + atan(radical(2)/4)
    return pi,theta,pi/theta,radical


def exact_modes(data,jet):
    """Enclose exact low modes by independently testing 2^-140 dyadic error.

    Constants in constants() have error below 2^-230. Each low mode uses at
    most three bounded rational coefficients and the denominators exceed one.
    """
    pi,alpha,t,radical = constants()
    kappa,mix = basis()
    assert all(abs(x)<100 for row in [kappa,*mix] for x in row)
    q2,q3,q6 = map(radical,(2,3,6))
    assert F("1.644")<t<F("1.645") and all(abs(x)<1 for x in jet[:3]+jet[5:])
    def poly(a):
        return a[0]+t*(a[1]+t*a[2])
    count = 0
    for orb,f in SITES:
        a = {"w24":jet[6],"w6d":jet[24],"w16":0}[orb]
        b = {"w24":jet[7],"w6d":0,"w16":jet[16]}[orb]
        p = jet[5]
        h,l = (F(0),F(0))
        if orb=="w24":
            h = F(1,2) if f==5 else -F(1,4)
            l = 0 if f==5 else -1/(2*q2)
        if orb=="w16":
            h = -1/q6 if f==0 else 0
            l = (1 if f==0 else -1)/(2*q3)
        expected = {
            (0,1,1): a*SIGNS[f],
            (2,0,0): -p/4 if (orb,f) in (("w24",5),("w24",1),("w16",4)) else 0,
            (-1,2,0): b*h,
            (-1,2,1): b*l-SIGNS[f]*a*a*poly(kappa)/(2*t-1)
        }
        if orb=="w24":
            for z in (0,1):
                expected[1,1,z] = a*p*poly(mix[2*f+z])/((1+t)*(q2 if z else 1))
        for m,n,P,Q,c,d,z,*hx in data[orb][f]:
            assert max(map(abs,(m,n,c,d)))<100 and 0<=P<=3 and 0<=Q<=3
            assert abs(m+t*n-F("2.75"))>F(".01")
            if m+t*n<F("2.75"):
                assert not (P or Q)
                assert (c,d)==((0,0) if (m,n)==(2,0) else (m,n))
                coeff = expected.pop((m,n,z))
                assert abs(dyadic(hx)-coeff) < F(1,1<<145)
                count += 1
        assert not any(expected.values())
    assert count==18
    return pi,alpha,t
