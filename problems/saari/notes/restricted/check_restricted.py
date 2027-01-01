"""Exact identities used by the spatial restricted and planar frequency arguments.

This is an arithmetic companion, not a symbolic ODE solver. It tests the
stated formulas without replacing the field and valuation arguments.
"""
import sympy as sp

Q = sp.Rational


def zero(expr):
    assert sp.cancel(sp.expand(expr)) == 0, expr


def equations():
    x,y,z,X,Y,Z,a,b,m,n = sp.symbols("x y z X Y Z a b m n")
    l,k = sp.symbols("l k")  # inverse lengths
    A,B = m*l**3+n*k**3, m*a*l**3+n*b*k**3
    P = (1-A)*x+B
    R,S = x*x+y*y+z*z,y*y+z*z
    kinetic = X*X+Y*Y+Z*Z+z*z
    dr = l*((x-a)*X+y*Y+z*Z)
    ds = k*((x-b)*X+y*Y+z*Z)
    vec = {x:X,y:Y,z:Z,X:2*Y+P,Y:-2*X+(1-A)*y,Z:-A*z,
           l:-l*l*dr,k:-k*k*ds}

    def D(f):
        return sp.expand(sum(sp.diff(f,v)*u for v,u in vec.items()))

    F = R/2+m*l+n*k
    zero(D(kinetic)-2*D(F))
    W = (z*Y-y*Z)/S
    zero(D(S)**2/(4*S)+S*W**2-Y**2-Z**2)
    zero(D(S)*y/(2*S)+z*W-Y)
    k2 = P**2+(1-A)**2*S+3*(m*dr**2*l**3+n*ds**2*k**3)
    k2 += 2*P*Y-2*(1-A)*y*X+(1-A)*(kinetic-2*z*z)
    zero(D(D(F))-k2)
    k3 = -4*A*D(R)-2*D(A)*R+6*B*X-4*B*y+2*D(B)*x
    zero(D(D(D(R)))-k3)
    # The acceleration of the shifted origin contributes a to H.
    R0 = (x-a)**2+S
    T = (X-y)**2+(Y+x-a)**2+Z**2
    H = a+B-a*A
    zero(D(D(R0))-(2*T-2*A*R0+2*H*(x-a)))
    zero(D(T)-(-A*D(R0)+2*H*(X-y)))
    print("PASS both inertial scalar equations about a moving center")
    print("PASS independent differentiation of the Jacobi, F'' and R''' identities")


def simultaneous_zero():
    r,k,E,m = sp.symbols('r k E m',nonzero=True)
    s = -k*r*(1+E*r+E**2*r**2)
    def lead(f, power):
        return sp.expand(sp.series(sp.cancel(f*r**3),r,0,power+4).removeO()).coeff(r,power+3)

    zero(lead(1/r+k/s,0)-E)
    zero(lead((m/r**3+k*m*sp.diff(s,r)**2/s**3),-3))
    zero(lead((m/r**3+k*m*sp.diff(s,r)**2/s**3),-2)+m*E)
    x = (r*r-s*s)/2
    A = m/r**3+k*m/s**3
    P = -m*(x+Q(1,2))/r**3-k*m*(x-Q(1,2))/s**3
    P0,A0 = lead(P,-3),lead(A,-3)
    zero(P0+m*(1+k**-2)/2)
    zero(A0-m*(1-k**-2))
    zero(lead(A,-2)-3*m*E/k**2)
    zero(P0**2-A0**2/4-m**2/k**2)
    zero(lead(x.subs(k,1),3)+E)
    h = sp.Symbol('h')
    zero((3*h)**2*(9*h*h/16)-(-9*h*h/2)**2/4)
    print("PASS simultaneous zero, equal-mass resonance and hidden-pole incompatibility")


def single_zero():
    r,h,a,s,x = sp.symbols("r h a s x", nonzero=True)
    m,y,t = sp.symbols("m y t")
    # Cancel the two singular meridional velocity terms before taking orders.
    S = r*r-x*x
    zero(h*h+(r*s-x*h)**2/S-(r*r*h*h-2*r*s*x*h+r*r*s*s)/S)
    zero((r*s-x*h)/S-h/x-(r*s/S-r*r*h/(S*x)))
    # The horizontal equation at c=3/2 sees y only at b=5/2.
    C = -m/a
    D = lambda f: sp.diff(f,r)*s*r**(-Q(1,2))
    X,Y,T = C/r,y*r**(-Q(5,2)),t/r
    A,H = m/r**3,a
    horizontal = sp.expand(r**4*(D(D(X))-2*D(Y)+A*X))
    hidden = sp.expand(r**Q(11,2)*(D(D(Y))+A*Y)/y)
    radial = sp.expand(r*(D(D(r*r))-2*T+2*A*r*r-2*H*X))
    power = sp.expand(r**Q(5,2)*(D(T)+A*D(r*r)-2*H*(D(X)-Y)))
    sol = sp.solve([horizontal,hidden,radial],[m,y,t],dict=True)
    assert len(sol)==1
    zero(sol[0][m]+10*s*s)
    zero(sol[0][y]-Q(3,2)*s*C.subs(sol[0]))
    zero(power.subs(sol[0])-Q(99,2)*s**3)
    basic = sp.solve([horizontal,radial,y],[m,y,t],dict=True)
    basic = [row for row in basic if row[m] != 0]
    assert len(basic)==1
    zero(basic[0][m]+Q(5,2)*s*s)
    zero(power.subs(basic[0])-Q(9,2)*s**3)
    print("PASS one vanishing distance, shifted scalar residuals 9*s^3/2 and 99*s^3/2")


def leading_motion():
    c,w = sp.symbols('c w')
    A = -1-c**2-(w-c)**2
    zero(w**3+w*A+sp.diff(A,c)*(-1-c**2)+2*A*c-(2*c-3*w))
    u,v = sp.symbols("u v")
    shifted = A-u
    # Now lambda = w can vary, u and v represent its derivatives.
    deriv = sp.diff(A,c)*(-1-c**2)+sp.diff(A,w)*u-v
    zero(v+3*w*u+w**3+w*shifted+deriv+2*shifted*c-(2*c-3*w))
    for i in (sp.I,-sp.I):
        zero(A.subs({c:i,w:2*i/3})-Q(1,9))
    j = sp.symbols('j')
    zero((1/(j*(j+2))+1/((j-2)*(j-4))-2/(j*(j-2)))*
         j*(j+2)*(j-2)*(j-4)-24)
    H = sp.Matrix([[j*(j+2),0,0,-1],[0,(j-2)*(j-4),0,-1],
                   [0,0,j*(j-2),-1],[1,1,-2,0]])
    zero(H.det()-24*j*(j-2))
    print("PASS forced frequency and nonresonant coefficient determinant")


def puiseux():
    # Obtain the order-three equations directly from (9), keeping all
    # order-two integration constants. Do not insert any order-three data.
    a,d,c,n,u = sp.symbols('a d c n u',nonzero=True)
    p0,K = 1/(c*c*d),-9*a/8
    p2,p3,q2,q3,v2,v3,V2,V3 = sp.symbols("p2 p3 q2 q3 v2 v3 V2 V3")
    P = p0*u**-2*(1+p2*u**2+p3*u**3)
    B = -a/8+K*(q2*u**2+q3*u**3)
    z = u**-1*(1+v2*u**2+v3*u**3)  # divided by z0
    H = 1+V2*u**2+V3*u**3
    T = 9*n*c**3*u**3

    def op(y,k):
        return u*sp.diff(y,u)+k*y

    def term(f,j):
        return sp.expand(f).coeff(u,j)

    p = op(op(P,3),3)-H*P+a*H-d*T
    q = op(op(B,-3),-3)-H*B+a*H-d*T
    v = op(op(z,0),0)-H*z
    norm = (P-a)*(B-a)-K*p0*z*z
    eqs = [term(p,1),term(q,3),term(v,2),term(norm,1)]
    sol = sp.solve(eqs,[p3,q3,v3,V3],dict=True)
    assert len(sol)==1
    zero(sol[0][V3]+5*d*9*n*c**3/(8*K))
    zero(sol[0][p3]+d*9*n*c**3/(24*K))
    f = a*(P+B)/2+n*c*u
    zero(term(f,-1))
    zero(term(f,1).subs(sol[0])-7*n*c/6)
    print("PASS exact third-order system, no dependence on free data at order two")
    print("Opposite coefficients",term(f,-1),sp.factor(term(f,1).subs(sol[0])))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    equations()
    simultaneous_zero()
    single_zero()
    leading_motion()
    puiseux()
