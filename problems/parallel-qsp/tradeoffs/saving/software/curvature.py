#!/usr/bin/env python3
"""Local curvature checks for Section 2.
Run with CPython 3.12 and its standard library. The rational checks bound
continuum inequalities. Floating experiments are diagnostics only.
"""
from fractions import Fraction as F
import cmath, math

def require(condition, *context):
    if not condition:
        raise ValueError(context)

def exact_coefficients():
    # Normalize g=1. d2^2 <= d1^2/400 and d1^2 >= .99^2 in the cone.
    gap = F(99,100)
    beta = F(1,100)
    H = F(2,100000)
    eta = F(1,10**6)
    require(2*H**2+H**4 < eta)
    # D_+^2 D_-^2 - |z|^4 + .8 |z|^2 is bounded above by -slack
    slack = ((F(6,5)-eta)-(F(14,5)+eta)/400)*gap**2-(1+eta)
    require(slack > F(16,100))
    avg = beta**2/6/(1-beta/gap)**2
    require(avg < F(1,1000))
    c2 = F(19,100)
    require(F(4,5)/4-avg > c2)
    # Outside 4g the endpoint-height cost plus the two Taylor remainders
    # are bounded by the following multiple of g^2 / |z|^2.
    outer = F(1,2)*(1+H**2)/(1-F(1,4))**2+beta**2/6/(1-beta/4)**2
    require(outer<1)
    # Inner worst average is at the real origin. For |z|<2,
    # J >= log(beta)-1-log(4) > -8 by exp(7)>400.
    require(sum(F(7**j, math.factorial(j)) for j in range(11))>400)
    # For |z|>=2 compare (|z|-beta)/(|z|+1+H) >= 1/2.
    require(2*(2-beta) >= 3+H)
    require((F(9,10)*c2)/(8+c2)>F(1,50))
    print("Rational bounds", "slack", float(slack), "average", float(avg),
          "far", float(outer), "cone", c2)

def exact_geometry():
    # r=1 in the current disk. All the fraction comparisons are exact.
    count=0
    for B in (64, 257, 2**16, 2**60, 2**120):
        lam=F(1,B**10)
        shift=2*lam
        # The forbidden gap with endpoint perturbations.
        g0=(10**6*lam-2*shift)/2
        require(g0>=10**5*lam and g0/100>shift)
        # A surviving probe can flank every interior center at child scale.
        h=F(1,100*B)
        require(h>10**6*lam+2*shift and 2*h+F(1,4)<F(2,5))
        require(F(1,8)+F(1,2*B)<F(1,4))
        require((2*h)**2+lam**2<(F(1,10*B))**2)
        # A point with height <= lambda times the parent radius outside
        # that parent's next child sees a cone of slope below 1/20.
        require(401*(4*B*lam)**2<1)
        # Minimum gap after restricting both probes to 3/4 of the disk.
        require(F(3,4)+shift<1)
        # Child center displacement plus subsequent motion, relative to parent.
        require(F(1,8)/(1-F(1,B))+F(3,4*B) < F(3,4))
        count+=1
    for C0,L,tau in ((100,10**6,F(1,20)),(100,10**8,F(1,1000))):
        # Powers of B in coarse failure count, fine count / number of patches,
        # adjacent width ratio / rho, q^2/(aH), and gamma0/a (apart from H).
        exponents=(16-C0, 16-C0-L*(1-2*tau), -L**2+L*tau+4,
                   2*C0-2*L*tau, 2*C0-18*L)
        require(all(x<0 for x in exponents), exponents)
    print("Geometry", count, "B values; patch exponent regimes",2)

def chord(A,b,hp,hm):
    # Numerically stable dimensionless J, for |z| >= .99.
    z=complex(A,b)
    X=A*A+b*b
    avg=-sum(((.01/z)**(2*j)).real/(2*j*(2*j+1)) for j in range(1,7))
    if X<9:
        endpoint=math.log((((A-1)**2+b*b+hp*hp)*((A+1)**2+b*b+hm*hm))/(X*X))
    else:
        shift=-2*(A*A-b*b)+1+hp*hp*((A+1)**2+b*b)+hm*hm*((A-1)**2+b*b)+hp*hp*hm*hm
        endpoint=math.log1p(shift/(X*X))
    return avg-endpoint/4

def chord_sweep():
    low, far, count=math.inf,0.,0
    for A in (.99,.999,1,1.00002,1.25,2,3,4,6,9,*[2.**k for k in range(4,121)]):
        for t in (-.05,-.049,-.003,0,.003,.049,.05):
            for hp in (1e-16,2e-5):
                for hm in (1e-16,2e-5):
                    b=t*A
                    J=chord(A,b,hp,hm)
                    X=A*A+b*b
                    low=min(low,J*(1+X))
                    if X>=16:
                        far=max(far,abs(J)*X)
                    count+=1
    require(low>.19 and far<1)
    bad=chord(0,1,2e-5,2e-5)
    require(bad<0)
    print("Cone sweep", count, "min J(1+X)",low, "max far |J|X",far, "vertical J",bad)

def logcos(z):
    E=math.exp(-2*abs(z.imag))
    return abs(z.imag)-math.log(2)+.5*math.log1p(2*E*math.cos(2*z.real)+E*E)

def check_polynomial(k, small):
    # Core T_n(x)+i*sinh(k), n=2^k. Add two imaginary roots at i*a and i.
    # All representatives are conjugated into the upper half plane.
    # The core norm is cosh(k) and the full product attains the product
    # of the three maxima at +/-1. No grid estimate of the norm is used.
    n=2**k
    nu=k/n
    c=math.cosh(nu)
    s=math.sinh(nu)
    r0=2.**(-8 if k<=50 else -10)
    a=r0/8
    logM=math.log(math.cosh(k))+.5*(math.log1p(a*a)+math.log(2))
    def zeta(j):
        u=math.pi*(j+.5)/n
        return complex(c*math.sin(u),s*math.cos(u))
    def U_m(x,h):
        # |x-z_j|^2+h^2=(x cosh(nu)-cos(theta_j))^2+Y^2.
        Y=math.sqrt((1-x*x)*s*s+h*h)
        z=complex(x*c,Y)
        u=n*cmath.acos(z)
        U=logcos(u)-logM
        mass=-n*(cmath.tan(u)/cmath.sqrt(1-z*z)).imag*h*h/Y
        for b in (a,1):
            d=x*x+h*h+b*b
            U+=.5*math.log(d)
            mass+=h*h/d
        return U,mass
    if small:
        # Cross-check the complex formulas against all explicit roots.
        roots=[zeta(j) for j in range(-n//2,n//2)]+[1j*a,1j]
        err=0
        for x in (-1.,-.23,0.,.1,.5,1.):
            for h in (2.**-20,.012,.1,.25):
                Us,ms=U_m(x,h)
                ds=[abs(z-x)**2+h*h for z in roots]
                Ud=.5*math.fsum(math.log(v) for v in ds)+(n-1)*math.log(2)-logM
                md=math.fsum(h*h/v for v in ds)
                err=max(err,abs(Us-Ud),abs(ms-md))
        require(err<2e-8,err)
        print("Direct root comparison",n+2,"max absolute error",err)
        return
    def witness(anchor):
        # Choose the indexed projection nearest the target and solve U=1.
        j=round(n*math.asin(anchor/c)/math.pi-.5)
        z=zeta(j)
        left,right=0.,1.4*nu
        require(U_m(z.real,left)[0]<0 and U_m(z.real,right)[0]>1)
        for _ in range(75):
            h=(left+right)/2
            if U_m(z.real,h)[0]<1:
                left=h
            else:
                right=h
        require(abs(U_m(z.real,right)[0]-1)<1e-10)
        require(math.hypot(z.imag,right)<2*z.imag) # d >= Im z
        return z,right
    B=8 if k<=50 else 16
    lam=B**-10
    require(a>lam*r0)
    # All core roots near the center are low, the root at i*a is inside
    # the top disk with high clearance, and i is outside the top disk.
    require(math.hypot(s,1.4*nu)<lam*r0)
    least=1.e10
    count=0
    for f in (-.58,-.21,0,.38,.67):
        for j in range(5,19):
            gap=r0*2.**(-j)
            if gap<2e5*lam*r0:
                continue
            z1,h1=witness(f*r0-gap)
            z2,h2=witness(f*r0+gap)
            t=(z1.real+z2.real)/2
            g=(z2.real-z1.real)/2
            require(1.e5*lam*r0<=g<=r0/16)
            require(max(abs(z1.real),abs(z2.real)) <=.75*r0)
            require(max(h1,h2)<=2*lam*r0)
            mass=U_m(t,g)[1]
            # Each root's projection is at spacing at most c*pi/n.
            # Subtracting 2 is conservative for the open interval.
            lower=1.98*g*n/(math.pi*c)-2
            least=min(least, lower/mass)
            count+=1
    require(count>0 and least>.4)
    print("Complex polynomial",n+2,"probe pairs",count,"min projection lower bound/mass",least)


def pressure_trials(k):
    # A second finite experiment targets the strengthened occupancy count.
    # Use the actual K at a fixed radius and a sliding lattice across a region
    # of comparable pressure. No asymptotic constants are inferred.
    n=2**k
    nu=k/n
    c=math.cosh(nu)
    s=math.sinh(nu)
    a=2.**-11
    r=.12
    logM=math.log(math.cosh(k))+.5*(math.log1p(a*a)+math.log(2))
    roots=[]
    for j in range(n):
        u=math.pi*(j+.5)/n
        roots.append(complex(c*math.cos(u),s*math.sin(u)))
    roots.extend((1j*a,1j))
    def U(x,h):
        Y=math.sqrt((1-x*x)*s*s+h*h)
        res=logcos(n*cmath.acos(complex(c*x,Y)))-logM
        return res+.5*math.log((x*x+h*h+a*a)*(x*x+h*h+1))
    def K(t,m):
        def terms():
            for j in range(m):
                theta=math.pi*(j+.5)/m
                yield U(t*math.cos(theta),t*math.sin(theta))*math.sin(theta)
        return 2*math.fsum(terms())/(t*m)
    k1,k2=K(r,8192),K(2*r,8192)
    err=max(abs(K(v,4096)/w-1) for v,w in ((r,k1),(2*r,k2)))
    delta=k2/k1-1
    require(delta>0 and k1>0 and err<1.e-6,delta,k1,err)
    failures=0
    passed=0
    ratios=[]
    for j in range(4,10):
        w=r*2**(-j)
        count=0
        for index in range(-2**(j-3),2**(j-3)+1):
            x=index*w
            hits=sum(abs(z-x)<=w for z in roots)
            if hits<k1*w/50:
                count+=1
                failures+=1
            else:
                passed+=1
        ratios.append(count*w*w/(r*r*delta))
    require(failures>0 and passed>0 and max(ratios)<1)
    print("Occupancy",n+2,"passes",passed,"failures",failures,
          "max F w^2/(delta r^2)",max(ratios),"K quadrature refinement",err)

if __name__=="__main__":
    exact_coefficients()
    exact_geometry()
    chord_sweep()
    for k in (10,13,50,58,64):
        check_polynomial(k,k<20)
    for k in (10,13):
        pressure_trials(k)
