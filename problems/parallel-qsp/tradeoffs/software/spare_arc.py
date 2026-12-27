"""Directed rational enclosures for the allocation at variable cubic width."""
from fractions import Fraction as Q
from math import factorial
from szego import bounds,check,exp_bounds,pi_bounds


def arc():
    a0 = bounds(Q(0),12784645)[0]
    p = bounds(Q(".71088"),8918006)[0]
    q = bounds(Q(".71089"),8917875)[0]
    check(2*p[0]>a0[1] and 2*q[1]<a0[0],"threshold")
    a43,d43 = bounds(Q(".43"),11510418)
    a55,d55 = bounds(Q(".55"),10627627)
    a71,d71 = bounds(Q(".711"),8916439)
    a87,d87 = bounds(Q(".872"),6174646)
    a33,d33 = bounds(Q(1,3),12033765)
    check(d43[0]>Q(3,2) and d55[0]>Q(1,2),"positive curvatures")
    check(d71[0]>-Q(65,100) and d33[0]>Q(225,100),"mixed curvatures")
    check(a55[0]+a87[0]>a33[1],"third-slot location")


def bracket(t):
    # Outward rounding keeps subsequent rational denominators small.
    u = 10**15
    p,q = exp_bounds(t)
    return Q(p*u//1,u),Q(q*u//1+1,u)


def box(l,h,r,R):
    """Bounds for minus a''(s) at t between l and h."""
    def term(a,b,n):
        return min(a*r**n,a*R**n),max(b*r**n,b*R**n)
    terms = (term((2*l-1)**3,(2*h-1)**3,4),
             term(-4*h*h+2*l+2,-4*l*l+2*h+2,3),
             term(12*l*l-10*h+4,12*h*h-10*l+4,2),
             term(-6*h-2,-6*l-2,1))
    F,G = (sum(t[i] for t in terms)-3 for i in (0,1))
    # exp(t)+exp(2t)(t-1) and 1+exp(2t)(2t-1) increase.
    A = (r+term(l-1,l-1,2)[0])/2
    B = (R+term(h-1,h-1,2)[1])/2
    u = bracket(l)[1]
    v = bracket(h)[0]
    d = 1+min(r*r*(2*l-1),u*u*(2*l-1))
    D = 1+max(R*R*(2*h-1),v*v*(2*h-1))
    if min(F,A,d)<=0:
        return False
    lo,hi = Q("3.14159"),Q("3.14160")
    if (lo**2*F*r*r/4)**2*A <= (Q(23,10)*D**3)**2:
        return False
    if h>Q("1.15") and (hi**2*G*R*R/4)**2*B >= (Q(44,10)*d**3)**2:
        return False
    return True


def verify():
    arc()
    p,q = pi_bounds()
    check(Q("3.14159")<p<q<Q("3.14160"),"pi")
    stack = [(Q(1,4),Q("1.15")),(Q("1.15"),Q("1.279"))]
    leaves = 0
    while stack:
        l,h = stack.pop()
        if box(l,h,bracket(l)[0],bracket(h)[1]):
            leaves += 1
            continue
        check(h-l>Q(1,10**6),("curvature",l,h))
        mid = (l+h)/2
        stack.extend(((l,mid),(mid,h)))
    print("Verified",leaves,"curvature boxes and .71088 < B* < .71089")


if __name__=="__main__":
    verify()
