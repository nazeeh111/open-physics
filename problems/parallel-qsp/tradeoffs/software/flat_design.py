"""Propose cubic factors peaking at the origin by cancelling log harmonics.

The nonlinear solve only proposes filters. The separate verifier uses
exact rational arithmetic and the requested Gaussian parameter.
"""
from decimal import Decimal as D, localcontext
from math import pi
from cmath import exp


def initial(m, tau, rho):
    """A perturbed uniform arc in the disk coordinate for a linear factor."""
    n = m//6
    scale = (float(tau)/(4*m*float(rho)))**.5
    roots = []
    for j in range(m//2):
        angle = pi*(j+.5)/m
        z = 1j*angle
        for _ in range(16):
            r = .5*float(rho)*exp(-2*z)
            z -= (z-r-1j*angle)/(1+2*r)
        u = scale*exp(z)
        roots.append(2*u/(1+u*u))
    return [D(str(w)) for j in range(n) for w in
            (roots[j].imag, roots[2*n-1-j].real, roots[2*n-1-j].imag,
             roots[2*n+j].real, roots[2*n+j].imag)]


def mul(z,w):
    a,b = z
    x,y = w
    return (a*x-b*y,a*y+b*x)


def inverse(z):
    a,b = z
    r = a*a+b*b
    return a/r,-b/r


def disk(x,y,scale):
    """gamma/scale and its complex derivative for beta=x+iy."""
    u = 1-x*x+y*y
    v = -2*x*y
    a = (((u*u+v*v).sqrt()+u)/2).sqrt()
    if not a:
        raise ArithmeticError("disk branch")
    b = v/(2*a)
    c = inverse(((1+a)*scale,b*scale))
    return mul((x,y),c),mul(c,inverse((a,b)))


def triples(v):
    for j in range(0,len(v),5):
        a,b,c,d,e = v[j:j+5]
        yield ((b+d,a),(b,c),(d,e))


def moments(v,scale,target,n):
    r = [D(0)]*n
    r[0] = -target
    jac = [[D(0)]*len(v) for _ in range(n)]
    for i,row in enumerate(triples(v)):
        for j,(x,y) in enumerate(row):
            z,g = disk(x,y,scale)
            z2 = mul(z,z)
            u = z
            for k in range(n):
                r[k] += mul(u,z)[0]/(k+1)
                a,b = mul(u,g)
                jac[k][5*i+2*j] -= 2*b
                if j != 1:
                    jac[k][5*i+3] += 2*a
                if j != 2:
                    jac[k][5*i+1] += 2*a
                u = mul(u,z2)
    return r,jac


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def step(r,jac,damping):
    """Minimum-norm linearized step with optional damping."""
    n = len(r)
    A = [[dot(x,y) for y in jac]+[-t] for x,t in zip(jac,r)]
    for i in range(n):
        A[i][i] += damping
    for i in range(n):
        j = max(range(i,n), key=lambda j:abs(A[j][i]))
        A[i],A[j] = A[j],A[i]
        d = A[i][i]
        if not d:
            raise ArithmeticError("singular system")
        for k in range(i+1,n):
            a = A[k][i]/d
            for h in range(i+1,n+1):
                A[k][h] -= a*A[i][h]
    y = [D(0)]*n
    for i in range(n-1,-1,-1):
        y[i] = (A[i][n]-dot(A[i][i+1:n],y[i+1:]))/A[i][i]
    return [dot(y,c) for c in zip(*jac)]


def refine(v,scale,target,n,digits,steps):
    tol = D(10)**(-digits)
    damping = D(10)**-8 if digits<18 else D(0)
    r,jac = moments(v,scale,target,n)
    for _ in range(steps):
        if max(map(abs,r)) < tol:
            return v
        dx = step(r,jac,damping)
        rate = min(D(1),D('.04')/max(map(abs,dx)))
        old = dot(r,r)
        for j in range(15):
            w = [a+rate*b for a,b in zip(v,dx)]
            rw,jw = moments(w,scale,target,n)
            if dot(rw,rw)<old:
                v,r,jac = w,rw,jw
                if j==0:
                    damping /= 10
                elif j>=3:
                    damping *= 10
                break
            rate /= 2
        else:
            if damping:
                damping *= 100
            else:
                raise ArithmeticError("refinement failed")
    raise ArithmeticError("search limit")


def construct(m,n,rho,tau=1,start=None,bits=320):
    if m<6 or m%6 or n<1 or 6*n>5*m or bits<64:
        raise ValueError("size")
    rho,tau = D(rho),D(tau)
    if min(rho,tau)<=0:
        raise ValueError("parameter")
    with localcontext() as ctx:
        ctx.prec = 44
        scale = (tau/(4*m*rho)).sqrt()
        target = m*rho/2
        if start is None:
            v = refine(initial(m,tau,rho),scale,target,n,13,45)
        else:
            v = [D(w) for w in start]
            if len(v)!=5*m//6:
                raise ValueError("start")
        digits = bits*3011//10000 + 3
        ctx.prec = digits+36
        scale = (tau/(4*m*rho)).sqrt()
        v = refine(v,scale,target,n,digits,10)
        a = [int((w*(1<<bits)).to_integral_value()) for w in v]
        return dict(bits=bits, roots=[[[x,y] for x,y in row] for row in triples(a)])
