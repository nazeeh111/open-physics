"""Rational tests for the constants in the Gaussian allocation theorem.

Write r=exp(t), c=r(t-1), theta=acos(c)+sqrt(1-c^2)/r. Then
b=r*c, a=sqrt((r+b)/2) and s=theta/pi decreases with t.
Only integer and rational operations are used, including the angle tests.
"""
from fractions import Fraction as Q
from math import isqrt, factorial


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def exp_bounds(t):
    check(0 <= t <= Q(4,3), "exp range")
    low = sum(t**j/factorial(j) for j in range(24))
    return low,low+2*t**24/factorial(24)


def pi_bounds():
    def atan(k):
        # Alternating series at 1/k. Stop at a negative term.
        lo = sum(Q((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(14))
        return lo,lo+Q(1,29*k**29)
    a,b = atan(5)
    c,d = atan(239)
    return 16*a-4*d,16*b-4*c   # Machin's identity


def cos_bounds(x):
    check(0 <= x <= 4, "cosine range")
    # Keep intermediate powers small even for long rational arguments.
    unit = 10**17
    t = Q((unit*x)//1,unit)
    f = sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(16))
    return f-1/Q(unit),f+t**32/factorial(32)+1/Q(unit)


def sqrt_bounds(x):
    check(x>=0, "negative square root")
    unit = 10**17
    j = isqrt((unit**2*x)//1)
    return Q(j,unit),Q(j+1,unit)


def times(t,box):
    ends = (t*box[0],t*box[1])
    return min(ends),max(ends)


def angle_test(s,t,above):
    # For s>0 the angles used below have 0 < pi*s - sin(phi)/r < pi.
    lo,hi = exp_bounds(t)
    c,d = times(t-1,(lo,hi))
    if s==0:
        # At the endpoint bracket the solution of r(t-1)=1.
        check(d<1 if above else c>1, "endpoint")
        return
    check(-1<c<=d<1 and c*d>0, "cos(phi)")
    v = sqrt_bounds(1-max(c*c,d*d))[0]
    w = sqrt_bounds(1-min(c*c,d*d))[1]
    p,q = pi_bounds()
    low,high = p*s-w/lo,q*s-v/hi
    check(0 < low <= high < p, "angle domain")
    check(d<cos_bounds(high)[0] if above else c>cos_bounds(low)[1],
          ("angle bracket",s,t))


def bounds(s,tick):
    x = Q(tick,10**7)
    y = x+Q(1,10**7)
    angle_test(s,x,True)
    angle_test(s,y,False)
    r,R = exp_bounds(x)[0],exp_bounds(y)[1]
    # Four corners enclose r^2(t-1), irrespective of sign.
    b = [v*v*t for v in (r,R) for t in (x-1,y-1)]
    B = min(b),max(b)
    A = sqrt_bounds((r+B[0])/2)[0],sqrt_bounds((R+B[1])/2)[1]
    if s==Q(1,3):
        upper = pi_bounds()[1]/2 * sqrt_bounds((R-B[0])/2)[1] * (
            1+(R-1)/(r*r+2*B[0]+1))
        check(upper<Q("1.314"), "derivative")
        # C3 = (4 - 2 Im(2 sqrt(z) - 2/sqrt(z)))/pi.
        lo = sqrt_bounds((r-B[1])/2)[0]
        hi = sqrt_bounds((R-B[0])/2)[1]
        low = 4*(1-hi*(1+1/r))/pi_bounds()[1]
        high = 4*(1-lo*(1+1/R))/pi_bounds()[0]
        check(Q(".0599")<low<high<Q(".0601"), "cubic constant")
    return A,B


# s, floor(10^7 t), lower and upper bound on a when used, lower bound on b.
DATA = [
    ("0",12784645,None,"1.896",None),
    ("1/20",12768195,"1.889",None,"3.54"),
    ("3/20",12635891,"1.848",None,"3.25"),
    ("1/6",12600765,None,"1.84",None),
    ("1/5",12519077,"1.813",None,"3.07"),
    ("6/25",12400583,"1.777",None,None),
    ("1/3",12033765,"1.668","1.675",None),
    ("2/5",11689428,None,None,"1.5"),
    ("21/50",11571812,None,"1.546","1.50"),
    ("11/20",10627627,None,None,".50"),
    ("3/5",10170306,None,"1.204",".10"),
    ("121/200",10121277,None,None,".05"),
    ("2/3",9461630,"1.05",None,None),
    ("67/100",9422858,None,"1.046","-.40"),
    ("7/10",9057900,None,None,"-.60"),
    ("157/200",7838382,None,".760",None),
    ("167/200",6950540,None,".625",None),
    ("5/6",6982798,".62",None,None),
    ("187/200",4461261,None,".325",None),
    ("197/200",2164787,".129",None,None),
]


def first_corner():
    # Integrate exp(-z^2/2) termwise, bounding its scaled normal CDF.
    x,y = Q("1.915990858"),Q("2.816359418")
    check(y>x>0 and x*x+y*y<12,"corner disk center")
    a,b = x,y
    re,im = Q(0),Q(0)
    u,v = x*x-y*y,2*x*y
    for j in range(61):
        coef = Q((-1)**j,(2*j+1)*2**j*factorial(j))
        re += a*coef
        im += b*coef
        a,b = a*u-b*v,a*v+b*u
    tail = 8*Q(6)**61/factorial(61)
    pl,pu = pi_bounds()
    error = max(abs(re+sqrt_bounds(t/2)[i]) for i,t in enumerate((pl,pu)))
    radius = Q(1,10**7)
    check(x*x+y*y+9*radius<12 and exp_bounds(Q(1))[1]**6<500,
          "derivative enclosure")
    check(error+abs(im)+tail+1000*radius**2<radius,"Rouche test")
    check((x+radius)*(y+radius)+pu/2<4*pl,"first argument")
    lo,hi = bounds(Q(1,3),12033765)[1]
    c,d = 2*lo-1,2*hi-1
    check(Q("3.513")<c<=d<Q("3.516"),"cubic curvature")
    check(Q("4.71")*(Q(5,12)+1/(2*Q("3.516")))>2*Q("1.314"),
          "positive derivative at threshold")
    check(Q(".16057")<(y-radius)**2/(4*d*d) and
          (y+radius)**2/(4*c*c)<Q(".16059"),"threshold bracket")


def run():
    first_corner()
    values = {}
    for s,t,a0,a1,b0 in DATA:
        (al,au),(bl,_) = bounds(Q(s),t)
        values[Q(s)] = (al,au)
        check((a0 is None or al>Q(a0)) and (a1 is None or au<Q(a1)), ("a",s))
        check(b0 is None or bl>Q(b0), ("b",s))
    for x,y,z in (("0",".985",".24"),(".2",".785",".67"),
                  (".05",".935",".42"),(".15",".835",".6")):
        a,b,c = [values[Q(t)] for t in (x,y,z)]
        if x=="0":
            check(a[1]-b[0]<c[0],"upper difference")
        else:
            check(a[0]-b[1]>c[1],("lower difference",x))
    check(bounds(Q("157/200"),7838382)[1][1] < Q("-.6"), "negative tail")
    check(exp_bounds(Q(1))[1]/2<Q("1.36"), "worst negative value")
    check(4/pi_bounds()[1]>Q(2,3)*Q("1.896"), "positive cubic gap")
    print("Verified",len(DATA),"Szego curve brackets, cubic constant and first threshold")


if __name__=="__main__":
    run()
