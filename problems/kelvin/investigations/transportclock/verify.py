"""Exact lower sum for the time and radius allocation in transport.tex.

Run with Python 3.11 or newer, with assertions enabled. External normal,
logarithm and exponential enclosures come from ../offsets/check.py.
"""
import bisect
import runpy
from operator import mul
from fractions import Fraction as F
from functools import cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE.parent/"offsets"/"check.py"))
U = P["U"]
normal, neglog, power = (P[k] for k in ("normal", "neglog", "power"))
down, up = P["down"], P["up"]
s, n, scale = F(8,25), 50, 10**9
T = 22
NR, NT, NZ = 300, 152, 512
Rmax = F(14,5)


def kernel_table():
    A = [[int(v) for v in row.split()] for row in (HERE/"allocation.txt").read_text().splitlines()]
    assert len(A)==n and all(len(row)==n and min(row)>0 for row in A)
    assert all(sum(row)==scale for row in A)
    assert all(sum(col)==scale for col in zip(*A))
    return A


def linear(C, B):
    """Interval for sum of rational coefficients times endpoint pairs at scale U."""
    lo=hi=0
    for x,(a,b) in zip(C,B,strict=True):
        if x<0:
            a,b=b,a
        lo += (a*x.numerator)//x.denominator
        hi -= (-b*x.numerator)//x.denominator
    return lo,hi


def expneg(t):
    return power(t,U,False),power(t,U,True)


def quantile(j):
    """Enclose chi-five quantile in standardized radius, using its cdf."""
    def cdf(x):
        a,b,c,d=normal(x)
        k=2*x*(1+x*x/3)
        return 2*a-U-up(k*F(d,U)),2*b-U-down(k*F(c,U))
    l,h=F(0),F(6)
    assert cdf(h)[0]*n > j*U
    for i in range(79):
        x=(l+h)/2
        a,b=cdf(x)
        if n*b < j*U:
            l=x
        else:
            assert n*a>j*U
            h=x
    assert n*cdf(l)[1] < j*U < n*cdf(h)[0]
    gap=-((cdf(l)[0]*n-j*U)//n)
    assert 0<=gap< U//10**22
    return l,gap


@cache
def moments(x):
    """Integrals of 2 z^k phi(z) on [0,x], k=0..5. None denotes infinity."""
    if x is None:
        phi0=normal(F(0))[2:]
        m=[(U,U),linear([F(2)],[phi0])]
        for k in range(2,6):
            m.append(linear([F(k-1)],[m[-2]]))
        return m
    a,b,c,d=normal(x)
    phi=(2*c,2*d)
    m=[(2*a-U,2*b-U),linear([F(2),F(-1)],[normal(F(0))[2:],phi])]
    for k in range(2,6):
        m.append(linear([F(k-1),-x**(k-1)],[m[-2],phi]))
    return m


def layers(x,y,z):
    """Moments in spatial radius of 2(phi(w)-phi(z)) dw on [x,y], multiplied by s^k."""
    if y==x:
        return [(0,0)]*6
    assert x is not None and (y is None or x<=y)
    X,Y=moments(x),moments(y)
    phi=(0,0) if z is None else normal(z)[2:]
    def row(k):
        q=0 if z is None else 2*(y**(k+1)-x**(k+1))/(k+1)
        return linear([s**k,-s**k,-q*s**k],[Y[k],X[k],phi])
    return [row(k) for k in range(6)]

def layer_primitive(r,z,err):
    """Cumulative smoothed ball value D and integral J of r² D, up to layer z."""
    a,b=1+r,abs(1-r)
    d=b/s if z is None else min(z,b/s)
    e=a/s if z is None else min(z,a/s)
    m=layers(F(0),d,z)[2]
    if r==0:
        l,h=linear([1/s**2],[m])
        return (max(l,0),min(h+err,U)),(0,0)
    W=layers(d,e,z)
    c=1/(4*r)
    l,h=linear([F(r<1)/s**2,c*(1-r*r)/s**2,1/(2*s*s),-c/s**2],
               [m,W[1],W[2],W[3]])
    C=[16*min(F(1),r**3),-3*a*a*b*b,2*a**3+6*a*b*b,-3*(a*a+b*b),F(1)]
    f,g=linear([v/(48*s**2) for v in C],[m,W[1],W[2],W[3],W[5]])
    return (max(l,0),min(h+err,U)),(max(f,0),min(g+err,-(-U//3)))


def discrete_layers(r,cuts):
    previous=[(0,0),(0,0)]
    data=[[],[],[],[]]
    for z,err in cuts:
        row=layer_primitive(r,z,err)
        for j,((a,b),(p,q)) in enumerate(zip(row,previous)):
            low=max(0,n*(a-q))
            high=min(U,n*(b-p))
            assert 0<=low<=high and high-low<U//10**18
            data[2*j].append(low)
            data[2*j+1].append(high)
        previous=row
    return data


def spatial(A,m):
    """Rates and radial integrals for each time stratum at all r nodes."""
    cuts=[quantile(i) for i in range(1,n)]+[(None,0)]
    print("strata",n,"quantile endpoints enclosed",flush=True)
    data=[discrete_layers(F(j,NR),cuts) for j in range(m+1)]
    for row in A:
        def dot(vec):
            return sum(map(mul,row,vec))
        yield [(dot(a)//scale,-(-dot(b)//scale),dot(c)//scale,-(-dot(d)//scale))
               for a,b,c,d in data]


def knots():
    """Rational lower chords for L. Grid in inverse-clock coordinate z."""
    def threshold(i):
        x=F(i,2*NZ)
        l,h,_,_=normal(x)
        return neglog(h)[0],neglog(l)[1]
    xs,ys=[0],[0]
    integral=0
    assert threshold(16*NZ)[0]>threshold(18*NZ)[1]
    for k in range(8*NZ,-7*NZ-1,-1):
        z=F(k,NZ)
        l,h=threshold(2*k)
        assert l>xs[-1] and h-l < U//10**18
        # a(z)= -log Phi(z) is convex. Each midpoint underestimates
        # its panel integral. L' is at most 9 on the moved endpoints.
        xs.append(l)
        ys.append(((l if z>=0 else h)*k + integral)//NZ - 9*(h-l))
        integral+=threshold(2*k-1)[0]
    assert xs[-1]>T*U
    def value(x):
        j=bisect.bisect_right(xs,x)-1
        d=xs[j+1]-xs[j]
        return ys[j]+(ys[j+1]-ys[j])*(x-xs[j])//d
    print("score knots",len(xs),flush=True)
    return value

def stratum(i):
    def cutoff(j):
        if j==n:
            return T*U,T*U
        if j==0:
            return 0,0
        return neglog(-(-(n-j)*U//n))[0],neglog((n-j)*U//n)[1]
    a,b=cutoff(i)
    x,y=cutoff(i+1)
    return a,b,x-b,y-a


def integrate_radius(nodes,L,den):
    if nodes[0][1]==0:
        return 0
    total=0
    assert nodes[-1][1]<U//2
    # Use the smallest and largest smoothed masses on each radial
    # panel and integrate a lower chord exactly using its radial mean.
    for j in range(1,len(nodes)):
        _,hi,p,q=nodes[j-1]
        lo,_,v,w=nodes[j]
        assert 0<=lo<=hi<=T*U
        volume=3*j*(j-1)+1
        a=L(lo)
        total+=volume*a
        if hi>lo:
            b=L(hi)
            z=v-q if b>=a else w-p
            h=max(0,min(volume*(hi-lo),z*den-volume*lo))
            total+=(b-a)*h//(hi-lo)
    return total//den


def clock(a,b,point,dl,dh,left,right):
    """Area under a time chord with exponential weight."""
    assert dl>0
    tl=expneg(b+point[1])[0]
    th=expneg(a+point[0])[1]
    el=expneg(dh)[0]
    eh=expneg(dl)[1]
    lo=U*(U-eh)//dh
    hi=-(-U*(U-el)//dl)
    l0,h0=U-hi,U-lo
    l1,h1=lo-eh,hi-el
    assert 0<l0<=h0 and 0<l1<=h1
    v=(l0 if left>=0 else h0)*left+(l1 if right>=0 else h1)*right
    return v*(tl if v>=0 else th)//(U*U)


def compute(A,label="mean full perimeter"):
    assert (Rmax*NR).denominator==1
    m=int(Rmax*NR)
    den=3*NR**3
    L=knots()
    total=0
    previous=0
    start=[(0,0,0,0)]*(m+1)
    panels=0
    for i,rates in enumerate(spatial(A,m)):
        a,b,l,h=stratum(i)
        k=max(3,int((h*NT)//(U+a))+1)
        if i==0:
            k=NT//4
        print_progress=i in (0,n//2,n-1)
        if i==n-1:
            k=3*NT//4
        def mesh(j):
            if i in (0,n-1):
                return j*j,k*k
            return j,k
        pt=(0,0)
        for j in range(1,k+1):
            u,v=mesh(j)
            d,e=u*l//v,-(-u*h//v)
            state=[(x+d*f//U,y-(-e*g//U),z+d*r//U,w-(-e*s1//U))
                   for (x,y,z,w),(f,g,r,s1) in zip(start,rates,strict=True)]
            value=integrate_radius(state,L,den)
            total+=clock(a,b,pt,d-pt[1],e-pt[0],previous,value)
            pt=(d,e)
            previous=value
        panels+=k
        start=state
        if print_progress:
            print("stratum",i+1,"time panels",panels,"partial integral x10^12 down",total*10**12//U,flush=True)
    tail=(T*T+2*T+2)*expneg(T*U)[1]
    area=F(3*total-tail,3*U)
    target=8*(36*P["PL"])**2*(area/s)**6
    l,h=0,6*10**12
    while h-l>1:
        m=(l+h)//2
        if F(m,10**12)**6 < target:
            l=m
        else:
            h=m
    assert area>0 and F(l,10**12)**6<target<=F(h,10**12)**6
    assert area>F(24231028330,10**11)
    print("radial panels",int(Rmax*NR),"clock panels",panels,"end time",T)
    print("radial integral x10^12 down",area*10**12//1)
    print(label+" x10^12 down",l,flush=True)
    return l


if __name__=="__main__":
    assert compute(kernel_table())>=5178702815699

