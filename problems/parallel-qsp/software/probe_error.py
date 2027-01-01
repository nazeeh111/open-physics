"""Continuous Gaussian error bracket and a rational Laurent tail certificate."""
from fractions import Fraction as Q
from math import ceil, floor
from heapq import heappop, heappush
from probe_check import cover, multiply, need

SCALE = 2**92


def ceiling(a,b):
    return -(-a//b)


def exponential(tlo, thi):
    """Inputs and outputs are scaled integers. Enclose exp(-t)."""
    B = SCALE
    e = 44
    p = 1<<e
    need(0 <= tlo <= thi < p*B, "argument of exponential")
    lo = B-ceiling(thi,p)
    hi = ceiling(B*B*p,B*p+tlo)
    for _ in range(e):
        lo = lo*lo//B
        hi = ceiling(hi*hi,B)
    return lo,hi


def bias(c,precision=10**7):
    """Maximize absolute error on the entire interval by certified subdivision.

    Each true point value lies between scaled integers. The heap uses upper
    bounds both from monotonicity on each side and from linear interpolation.
    Only the positivity, derivatives and change of variables in the paper
    are used. All rounding in the enclosure is outward.
    """
    B = SCALE
    m = len(c)
    need(m>0 and all(type(t) is Q and Q(1,4)<=t<=Q(3,10) for t in c), "coefficient range")
    need(type(precision) is int and 1<=precision<=10**9, "requested precision")
    vals = [(floor(t*B),ceil(t*B)) for t in c]
    glo = 9*m*B//16-sum(h for l,h in vals)
    ghi = 9*m*B//16-sum(l for l,h in vals)
    best = visits = 0
    witness = Q(0)

    def evaluate(z):
        nonlocal best,visits,witness
        visits += 1
        a,d = z.numerator,z.denominator
        w = a*a
        scale = B*d*(d+a)
        # Fold the taper into every packet to keep values bounded.
        x = y = B
        v = (8*d-a)**8
        den = B*d*d*(8*d)**8
        for l,h in vals:
            x = x*((scale+l*w)*v)//den
            y = ceiling(y*((scale+h*w)*v),den)
        y = min(B,y)
        lo,hi = exponential(glo*w//(d*d),ceiling(ghi*w,d*d))
        need(0 <= x <= y and lo <= hi, "invalid directed values")
        lower = max(0,x-hi,lo-y)
        if best < lower:
            best,witness = lower,z
        return x,y,lo,hi,max(y-lo,hi-x)

    active = []

    def push(a,b,x,y):
        near,far = (x,y) if a>=0 else (y,x)
        mono = max(near[1]-far[2], near[3]-far[0])
        secant = max(x[4],y[4])+ceil(2*B*m*m*(b-a)**2)
        heappush(active,(-min(mono,secant),a,b,x,y))

    zero = evaluate(Q(0))
    push(Q(-1),Q(0),evaluate(Q(-1)),zero)
    push(Q(0),Q(7,9),zero,evaluate(Q(7,9)))
    while (-active[0][0]-best)*precision > B:
        _,a,b,x,y = heappop(active)
        t = (a+b)/2
        mid = evaluate(t)
        push(a,t,x,mid)
        push(t,b,mid,y)
        need(visits<=200000, "bias subdivision budget")
    return Q(best,B),Q(-active[0][0],B),witness,visits


def tail(m):
    """Verify the degree-ten ellipse bound for each packet, then use Cauchy."""
    need(type(m) is int and m>=7 and m%2==1,"degree")
    x = [Q(-1,9),Q(17,9)]
    y2 = [Q(25,9),Q(0),Q(-25,9)]
    size = [u+v for u,v in zip(multiply(x,x),y2)]
    a = [1+x[0],x[1],Q(0)]
    a = [u+Q(3,10)*v for u,v in zip(a,size)]
    b = [1-x[0]/4,-x[1]/4,Q(0)]
    b = [u+v/64 for u,v in zip(b,size)]
    for _ in range(4):
        a = multiply(a,b)
    f = [-u for u in a]
    f[0] += 3
    cover(f,Q(-1),Q(1))
    return Q(4,3)*Q(3,32)**m
