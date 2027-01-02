"""Independent arithmetic checks for the direct three-site examples.

The Decimal operations choose dyadic proposals only. Exact inequalities
certify the supremum over every allowed two-site count, all continuous
polynomial maxima, the norm of every proposed packet, the assignment
cost and the claimed separation. A repeated-site gap has exactly one
stationary point of the modulus, by the logarithmic derivative.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from math import prod


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


@lru_cache(None)
def scale(n,r):
    """Return rational l,u bounding z=exp(-L(r/n)/n) from the paper."""
    s = n-r
    with localcontext() as ctx:
        ctx.prec = 36
        x,y = D(r)/n,D(s)/n
        lo,hi = D(0),D(1)
        for i in range(70):
            z = (lo+hi)/2
            lhs = (x*(1-z**n)/(1+z**r))**r*(y*(1-z**n)/(1+z**s))**s
            if lhs > z**(r*s):
                lo = z
            else:
                hi = z
        unit = 1<<50
        mid = int(unit*lo)
    factor = r**r*s**s
    def positive(a):
        return (factor*(unit**n-a**n)**n
                > n**n*(a*unit)**(r*s)*(unit**r+a**r)**r*(unit**s+a**s)**s)
    require(positive(mid-1) and not positive(mid+2),"two-site bracket")
    return Q(mid-1,unit),Q(mid+2,unit)


def proposal(n,r,z):
    s = n-r
    with localcontext() as ctx:
        ctx.prec = 60
        x = D(z.numerator)/D(z.denominator)
        a = 1+x**r
        rho = a*x**s/(1+x**s)
        c = n*rho/(r*(1-rho))
        h = (D("0.04")+c/5).sqrt()-D("0.1")
        power = r if r%2==0 else r-2
        B = x**(-r)*D("1.25")**(D(power)/(2*n))
        unit = 1<<37
        B = Q(int(B*unit)+1,unit)
        b = B/(1+B)
        u = [rho+r*t*(1-rho)/n for t in (-h,h+D("0.2"))]
        sites = [Q(int(v*unit),unit)*b for v in u]
        return B,b,[(sites[0],(r+1)//2),(sites[1],r//2),(b,s)]


def norm(sites):
    data=sorted(sites)
    def box(a,b):
        return prod((max(abs(x-a),abs(x-b))/(1-x))**m for x,m in data)
    maximum=max(box(Q(0),Q(0)),Q(1))
    for (a,_),(b,_) in zip(data,data[1:]):
        for k in range(31):
            t=(a+b)/2
            derivative=sum(Q(m)/(t-v) for v,m in data)
            if derivative>0:
                a=t
            elif derivative<0:
                b=t
            else:
                a=b=t
                break
        require(box(a,b)<=maximum,"unresolved interior maximum")
    return maximum


def run(d,q):
    n=d*q
    controls=[]
    for r in range(1,d//2+1):
        lo,hi=scale(n,r)
        expo=q*r*(d-r)
        controls.append((1/hi**expo,1/lo**expo,lo))
    winner=max(range(len(controls)),key=lambda i:controls[i][0])
    low,high,z=controls[winner]
    require(low>max(b for i,(_,b,_) in enumerate(controls) if i!=winner),
            "unresolved two-site maximum")
    r=winner+1
    require(r>=2 and r>=2*d//5,"count estimate")
    B,b,sites=proposal(n,r,z)
    require(0<sites[0][0]<sites[1][0]<b and norm(sites)==1,
            "three-site witness")
    for v,_ in sites[:2]:
        require(norm([(v,1),(b,q-1)])==1, "mixed packet")
    # All pure packets have norm B**q. The remaining packets cost >=1.
    achieved=B**(q*(d-r))
    gap_power=r if r%2==0 else r-2
    require((achieved/high)**(2*d)>=Q(5,4)**(gap_power*(d-r)),
            "insufficient gap")
    return r,int(1000000*achieved/high)


if __name__ == "__main__":
    print("d q winning_two_site_count attained_over_two_site_lower_ppm")
    for d,q in [(4,2),(5,2),(6,2),(7,2),(8,2),(9,2),(10,2),(11,2),
                (12,2),(7,3),(8,3),(11,3),(10,4),(9,5),(7,7),(6,9),(6,10)]:
        r,ppm=run(d,q)
        print(d,q,r,ppm)
