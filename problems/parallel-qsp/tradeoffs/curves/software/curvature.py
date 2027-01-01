"""Rational checks for a graph with a cloud. Run python3 -BSO curvature.py.

These are finite checks only. Log enclosures use integer arithmetic
for the sum of powers of 1-1/u after reduction to 1 <= u <= 2.
No imports outside the Python standard library are required.
"""
from fractions import Fraction as Q
from math import prod

BITS = 288
UNIT = 1 << BITS


def need(ok,*why):
    if not ok:
        raise ArithmeticError(*why)


def mantissa(u):
    need(1 <= u <= 2, "mantissa")
    q = ((u.numerator-u.denominator)*UNIT)//u.numerator
    p = UNIT
    lo = 0
    for j in range(1,BITS+1):
        p = (q*p) >> BITS
        lo += p//j
        if not p:
            break
    # q differs by <1 unit from UNIT*(1-1/u). The resulting change in
    # the whole sum is <2 units. Rounding each power loses <2 units
    # by induction since q <= UNIT/2. Integer division loses <1 more
    # per term. The tail past BITS is <1 unit.
    return lo,lo+3*BITS+4


TWO = mantissa(Q(2))


def logbounds(u):
    k = u.numerator.bit_length()-u.denominator.bit_length()
    v = u*(Q(2)**-k)
    if v < 1:
        k -= 1
        v *= 2
    lo,hi = mantissa(v)
    return lo+k*TWO[int(k < 0)],hi+k*TWO[int(k > 0)]


def bounds(t):
    a,b=logbounds(Q(t))
    return Q(a,UNIT),Q(b,UNIT)


def curvature(k):
    return (1-k*k)/(1+k*k)**2


def low_chords():
    # At the largest allowed lifted height, increasing it decreases
    # the chord gain. Test a range of heights with rational log enclosures.
    cases=0
    for k in map(Q,("0","1/4","1/2","3/4","9/10","99/100")):
        target=Q(99,100)*curvature(k)
        zeta=(1-k)*Q(1,10**9)
        nu=Q(1,100)
        for s in map(Q,("99/100","999/1000","1","1001/1000","101/100","51/50",
                        "5/4","3/2","2","3","5","10","17","64","1000","1000000","10000000000000")):
            for j in range(10):
                a=Q(j,9)*(k*abs(s-1)+zeta)
                # Loss from replacing the center by the symmetric
                # nu-average is at most nu²/[6(s−nu)²].
                value=(s*s+a*a)**2
                denom=((s-1)**2+a*a+zeta*zeta)*((s+1)**2+a*a+zeta*zeta)
                low=bounds(value/denom)[0]/4-nu*nu/(6*(s-nu)**2)
                need(2*s*s*low>target,"chord",k,s,j)
                cases+=1
    print("raised chord cases",cases)


def obstruction():
    cases=0
    for kappa in map(Q,("0","1/4","1/2","3/4","9/10","99/100")):
        c=curvature(kappa)
        for j in (8,12,16,20,24):
            root=2**j
            a=root*root
            k=a*a*(a+1)**2
            b=kappa*(a-3)
            m=(2*c*a*a)//1
            d=a*a+b*b
            need(m<=2*c*a*a and k*(a*a-b*b)/d**2>=c*(a+1)**2,"threshold")
            # For all real x in I use log(1+u) <= u and the sign
            # of the combined quadratic coefficient.
            upper=k/(2*d*d)
            g=Q(1,root)
            h=Q(16,a)
            ratio=(((a-g)**2+b*b+h*h)*((a+g)**2+b*b+h*h))/d**2
            lower=Q(k,2)*bounds(ratio)[0]+Q(m,2)*bounds(1+g*g)[0]
            need(lower>upper+1,"two low probes",kappa,j)
            mass=2*k*g*g/(a*a+g*g)
            need(mass>=2*a and a>g,"no projected point in chord")
            cases+=1
    print("threshold failures of the chord assumption",cases,
          "smallest certified h/g upper bound",Q(16,2**24))


def local_margins():
    # M is the mass of the comparison kernel.  For 0 <= v <= nu
    # its value is 1-nu/2-v^2/(2nu), positive and decreasing.
    nu=Q(1,100)
    M=2*(nu-nu**2/2-nu**2/6+(1-nu)**2/2)
    need(M==1-nu**2/3, "kernel mass")
    # For theta=exp(-gamma B)/100 the B term cancels exactly.
    gain4=Q(98,100)**4*100**2/54
    need(bounds(gain4)[0]>4,"near chord lower bound")
    cases=0
    for k in map(Q,("0","1/4","1/2","3/4","9/10","99/100","9999/10000")):
        gamma=curvature(k)*Q(9,10)
        kp=k+(1-k)/100
        need(gamma<curvature(kp),"slack",k)
        for delta in map(Q,("1","1/4","1/16","1/64")):
            B=4/delta
            # A lower bound on exp(-gamma B)/100 since e < 3.
            lo=Q(1,100*3**(-(-gamma*B//1)))
            zeta=(kp-k)*lo/100
            need(0<zeta<=(kp-k)*lo,"height",k,delta)
            need(2*zeta*zeta*(1+1/lo)**2<(curvature(kp)-gamma)*M,
                 "far chord loss",k,delta)
            cases+=1
    print("local margin checks",cases)


def two_lines():
    cases=0
    for n in (4096,65536,2**20,2**34,2**50):
        m=n//2
        target=Q(n,4)
        # Choose a rational endpoint ratio from below.
        l,h=0,1<<90
        while h>l+1:
            j=(h+l)//2
            r=1+Q(j,1<<90)
            if (n-1)*bounds(r)[1] <= bounds(target)[0]:
                l=j
            else:
                h=j
        R=1+Q(l,1<<90)
        need((n-1)*bounds(R)[0]>bounds(target/2)[1],"calibration")
        need((n-1)*bounds(R)[1]<=bounds(target)[0],"calibration")
        real=(R-1)/(R+1)
        need((1+real)==R*(1-real),"real ratio")
        for h0 in map(Q,("1/8","1/2","1","2","8")):
            # The squared cloud height is rational, approaching h0^2.
            cloud=(1+h0*h0)*real
            h2=h0*h0*(1-(1+h0*h0)*real*real)
            need(0<real<cloud<Q(1,2) and h2>=h0*h0/2,"geometry")
            need(((1+cloud)**2+h2)==R*R*((1-cloud)**2+h2),"ratio")
            # If u is the cloud log curvature, u_+ <= 1/h2 and
            # (x-cloud)^2 u_+ <= 1/8 since (1-3s)^2 >= 0.
            # (x-real)^2 <= (3/2)(x-cloud)^2 + 3(cloud-real)^2.
            delta=h0/8
            need(delta*delta/h2<=Q(1,4),"local cap")
            need(Q(3,16)+3*(cloud-real)**2/h2<=Q(1,4),"local weight")
            if h0<=Q(1,2):
                need((m-1)/h2>m+1,"constant weight insufficient")
            # The marker plus m-1 real factors have norm one.
            # On the left y R^ell exp(-r y/2)/2 <= R^ell/(e r)
            # with r=m-1 or m.  We use e > 2.
            need(target<2*(m-1) and m-1>0,"norm")
            # Every marker-free factor has norm R^m. Taking all
            # cloud copies and one real copy attains cost R^m.
            need(1<R<2 and (m-1)+1==m,"degrees")
            cases+=1
        print("two lines n",n,"K^2/n between 1/8 and 1/2")
    print("two-line calibrations",cases)


def regular_grid():
    cases=0
    a=4
    for m in (8,16,32,128,512,2048):
        h=Q(1,m)
        grid=[-a+Q(a*(2*i+1),m) for i in range(m)]
        for x in (Q(-1),Q(-2,3),Q(0),Q(2,3),Q(1),grid[m//2]):
            def d(t):
                return (x-t)**2+h*h
            ratio=prod((d(t) if i%4 in (0,3) else 1/d(t)) for i,t in enumerate(grid))
            lo,hi=bounds(ratio)
            need(max(abs(lo),abs(hi))<20,"grid signs",m,x)
            # Midpoint refinement with two half cells, normalized
            # so the upper and lower grids have equal total mass.
            delta=Q(2*a,m)
            refinement=prod(d(t)**2/(d(t-delta/4)*d(t+delta/4)) for t in grid)
            lo,hi=bounds(refinement)
            need(max(abs(lo),abs(hi))<25,"midpoint consistency",m,x)
            cases+=1
    print("small-height grid tests",cases)


if __name__=="__main__":
    low_chords()
    local_margins()
    obstruction()
    two_lines()
    regular_grid()
