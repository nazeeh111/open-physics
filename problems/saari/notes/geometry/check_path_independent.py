"""Independent exact checks of the path-divisor calculation.

Run locally with python3 -B check_path_independent.py. This checks selected algebraic identities.
"""
from sympy import Function, Matrix, QQ, cancel, diag, diff, series, symbols
from sympy.polys.fields import field


def check_metric_and_scaling():
    m1, m2, m3, m4, U = symbols("m1 m2 m3 m4 U")
    MA, MB = m1+m2, m3+m4
    WA, WB = m1*m2, m3*m4
    a, c = m1/MA, m4/MB
    muA, muB = WA/MA, WB/MB
    # Sum the six pair contributions in oriented path coordinates.
    T = Matrix.zeros(3)
    masses = (m1, m2, m3, m4)
    for i in range(4):
        for j in range(i+1, 4):
            v = Matrix([int(i <= k < j) for k in range(3)])
            T += (masses[i]*masses[j]/(MA+MB)) * (v*v.T)
    B = Matrix([[MA, -m3, 0], [-m1, m2+m3, -m4], [0, -m2, MB]])
    to_centers = Matrix([[1,0,0], [0,0,1], [a,1,c]])
    centered = diag(muA, muB, MA*MB/(MA+MB))
    assert all(cancel(e) == 0 for e in T*B-diag(WA,m2*m3,WB))
    assert all(cancel(e) == 0 for e in T-to_centers.T*centered*to_centers)
    omega2 = MA*(U/WA)**3
    g = MB*WA**3/(MA*WB**3)
    # Divide the rescaled radial equations by omega before comparing constants.
    assert cancel(muA*omega2*(WA/U)**2-U) == 0
    assert cancel(muB*omega2*g*(WB/U)**2-U) == 0
    assert cancel(muA*MA*U/WA-U) == 0
    assert cancel(muB*MB*U/WB-U) == 0
    s = symbols("s")
    A, C, D, L = [Function(n)(s) for n in ["A", "B1", "D", "L"]]
    X, Y, R = symbols("X Y R")
    Z = -2*m2*m3*a*c*R*A*C/(U*L**3)
    for ratio, factor, coefficient, common in [
        (Y*D/(a*R*A), A, 2*muA*m3/U, -c*C*D*Y/(a*L**3)),
        (X*D/(c*R*C), C, 2*muB*m2/U, -a*A*D*X/(c*L**3)),
    ]:
        direct = coefficient*(diff(common,s)+2*diff(factor,s)/factor*common)
        by_Z = ratio*diff(Z,s)+(2*ratio*diff(D,s)/D-diff(ratio,s))*Z
        assert cancel(direct-by_Z) == 0
    print("PASS six-pair mass metric, force matrix and both critical radial scales")


def check_angular():
    F, a, c, r, h, b = field("a,c,r,h,b", QQ)
    n, o = F.zero, F.one
    R = r/h**2
    Q = -1/c-R/a
    t = -2*R*Q
    d = 1+h+b-2*R*b/(a*Q)
    # The coordinate metric is 2uv + w^2/t. Its first two basis vectors
    # are precisely the first and second null columns.
    positions = [(o,n,n), (n,o,n), (R,Q,t)]
    velocities = [(n,n,Q), (n,d,-3*R*b), (R*b,Q*(b+h),-R*Q*(2*b+h))]

    def dot(x,y):
        return x[0]*y[1]+x[1]*y[0]+x[2]*y[2]/t

    def interval(edges,i,j):
        return tuple(sum(v[k] for v in edges[i:j]) for k in range(3))

    def biv(x,v,i,j):
        return x[i]*v[j]-x[j]*v[i]

    # m3=1. Divide each pair sum by m1*m4, in agreement with T/T13.
    mass = [a*r/(1-a), r, o, c/(1-c)]
    I0, I1, speed, uv, uw, vw = [n]*6
    for i in range(4):
        for j in range(i+1,4):
            weight = mass[i]*mass[j]/(mass[0]*mass[3])
            x = interval(positions,i,j)
            v = interval(velocities,i,j)
            I0 += weight*dot(x,x)
            I1 += weight*dot(x,v)
            speed += weight*dot(v,v)
            uv += weight*biv(x,v,0,1)
            uw += weight*biv(x,v,0,2)
            vw += weight*biv(x,v,1,2)
    assert not I0 and not I1
    # Inner product on bivectors induced by the coordinate metric.
    L2 = -uv**2+2*uw*vw/t
    ell = a*h**2+c*r
    J = (1+r)*ell-a*c*r*(h+1)**2
    K = c*r-a*h
    B = a*c*h*r*b/ell
    S = 1-a+r*(1-c)
    assert speed == ell/(2*a**2*c**2*r*h**2)*(J-2*K*B+B**2)
    assert L2 == -ell*S/(a**3*c**3*r*h**3)*(J-K*B)
    print("PASS speed and angular square from direct wedges over Q(a,c,r,h,b)")


def check_unit_ends():
    a, b, c, t = symbols("a b c t", nonzero=True)

    def dY(e):
        return diff(e,t)/(3*t**2)

    def at(e,p):
        return series(e,t,0,p).removeO().expand()

    v = a*t+b*t**2+c*t**3
    x, g, y = 1-v, a**-3, t**3
    q = 1-y
    M = y*x**3+q*g*v**3
    H = -y*q*M/2
    assert at(H,7) == -t**6
    PA = at(x**-2,3)
    PB = at(1/(g*v**2),1)
    JA = at(H*dY(dY(PA))+dY(H)*dY(PA)/2-2*x,3)
    JB = at(H*dY(dY(PB))+dY(H)*dY(PB)/2-2*v,1)
    assert JA.coeff(t,0) == -2
    assert JA.coeff(t,1) == 16*a/9
    assert JB.coeff(t,-2) == -4*a/9
    EB = (y*dY(dY(JB))).expand().coeff(t,-5)
    EA = (q*dY(dY(JA))).expand().coeff(t,-5)
    assert EB-EA == -8*a/81
    print("PASS unit terms from H and P with arbitrary b,c", EB, EA)


def check_shrinking_ends():
    g, t = symbols("g t", nonzero=True)
    y = 1/t
    q = 1-y
    R = y-g*q
    L = 2/y-2/(q*R)

    def dY(e):
        return -t**2*diff(e,t)

    f = cancel((2*L-dY(y*q*R)/(y*q*R))/3)
    P = cancel(-y*q*R*(2*f**2-dY(f)-L*f)-2)

    def D(e):
        return cancel(dY(e)+f*e)

    lhs = cancel(y*D(D(P/g+2/g+2))-q*D(D(P)))
    assert cancel(lhs.subs(t,0)+4*(g+1)**2/(81*g)) == 0
    print("PASS shrinking obstruction at infinity equals -4*(g+1)^2/(81*g)")


if __name__ == "__main__":
    check_metric_and_scaling()
    check_angular()
    check_unit_ends()
    check_shrinking_ends()
