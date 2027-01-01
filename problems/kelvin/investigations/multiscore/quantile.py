"""Rational lower certificate for quantile clocks in three dimensions.

No network and no numerical libraries. Run python3 -B quantile.py with
assertions on. The only input is the rational choice of the two parameters.
"""
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Assertions required")
W=10**18
N=480
M=12*N//5
NR=N+M
S=F(8,25)
BETA=F(123,200)
D=1<<150
WIDE=1<<220
assert 5*M==12*N and NR==1632


def floor(x):
    return x.numerator//x.denominator


def ceil(x):
    return -floor(-x)


def atan_pair(k):
    a=sum(F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(48))
    return a,a+F(1,97*k**97)


a,b=atan_pair(5)
c,d=atan_pair(239)
PL,PH=16*a-4*d,16*b-4*c
CONST=isqrt(floor(WIDE**2/(2*PH)))
assert 2*PH*CONST**2<=WIDE**2<=2*PL*(CONST+1)**2


@cache
def normal(x):
    """Phi(x), phi(x) enclosures at scale D by two positive series."""
    if x<0:
        a,b,c,d=normal(-x)
        return D-b,D-a,c,d
    assert x<=14
    v,z=(x*x).as_integer_ratio()
    alu=ahu=blu=bhu=0
    al=ah=bl=bh=WIDE
    for k in range(460):
        alu+=al
        ahu+=ah
        blu+=bl
        bhu+=bh
        i=z*(2*k+3)
        j=i-z
        al,ah=al*v//i,-((-ah*v)//i)
        bl,bh=bl*v//j,-((-bh*v)//j)
        if k>=144 and k*z>=v and bh<=2:
            break
    assert k*z>=v
    ahu+=2*ah
    bhu+=2*bh
    x1,x2=x.as_integer_ratio()
    return (D//2+D*x1*CONST*alu//(x2*WIDE*bhu),
            min(D,D//2-((-D*x1*(CONST+1)*ahu)//(x2*WIDE*blu))),
            D*CONST//bhu,-((-D*(CONST+1))//blu))


def logterm(a,b):
    """2 atanh(a/b), at scale D."""
    assert 0<=3*a<=b
    lo,hi=a*D//b,-((-a*D)//b)
    l=h=0
    u,v=lo,hi
    for i in range(1,102,2):
        l+=u//i
        h-=(-v)//i
        u=u*lo*lo//(D*D)
        v=-((-v*hi*hi)//(D*D))
    assert 3*D<103*3**103
    return 2*l,2*h+1


LOG2=logterm(1,3)


def nlog(x):
    """Enclose -log(x/D)."""
    assert 0<x<=D
    k=D.bit_length()-x.bit_length()
    if x<<k>D:
        k-=1
    y=x<<k
    lo,hi=logterm(D-y,D+y)
    return lo+k*LOG2[0],hi+k*LOG2[1]


def approx(l,h):
    """Return an integer whose error at scale W is at most one."""
    assert l<=h
    m=floor(W*(l+h)/2+F(1,2))
    assert m-1<=l*W<=h*W<=m+1
    return m


def phi(x):
    a,b,c,d=normal(x)
    return F(a,D),F(b,D),F(c,D),F(d,D)


def shifted(x,lo,hi):
    return (x*lo,x*hi) if x>=0 else (x*hi,x*lo)


def radius(j):
    """Approximations to the Gaussian ball mass and its radial primitive."""
    if not j:
        a,b,c,d=phi(1/S)
        return approx(2*a-1-2*d/S,2*b-1-2*c/S),0
    r=F(j,N)
    p=P=F(0)
    u=U=F(1,3)
    for e in [1,-1]:
        a,b,c,d=phi((r-e)/S)
        l,h=shifted(e,1-b,1-a)
        v,w=shifted(-e*S/r,c,d)
        p+=l+v
        P+=h+w
        l,h=shifted(e*(r**3-e)/3,1-b,1-a)
        v,w=shifted(-e*S*(r*r+e*r+1-S*S)/3,c,d)
        u+=l+v
        U+=h+w
    return approx(p,P),approx(u,U)


def quantile(i):
    """Survival and its negative logarithm, both approximated at scale W."""
    x=F(i,N)/S
    a,b,c,d=normal(x)
    l=2*(D-b)+floor(2*x*c)
    h=min(D,2*(D-a)+ceil(2*x*d))
    assert l>0
    return approx(F(l,D),F(h,D)),approx(F(nlog(h)[0],D),F(nlog(l)[1],D))


def gauss():
    """Legendre nodes and weights on [0,1] with verified brackets."""
    # P8(x)=(6435x^8-12012x^6+6930x^4-1260x^2+35)/128
    c=(35,0,-1260,0,6930,0,-12012,0,6435)
    def sign(x):
        a,b=x.as_integer_ratio()
        return sum(z*a**i*b**(8-i) for i,z in enumerate(c))>0
    out=[]
    pts=[F(0),F(1,3),F(2,3),F(9,10),F(1)]
    for a,b in zip(pts,pts[1:]):
        sg=sign(a)
        assert sg!=sign(b)
        for _ in range(133):
            m=(a+b)/2
            if sign(m)==sg:
                a=m
            else:
                b=m
        assert sign(a)!=sign(b)
        m=(a+b)/2
        der=abs(sum(i*z*m**(i-1) for i,z in enumerate(c) if i))/128
        err=(b-a)*sum(abs(i*(i-1)*z) for i,z in enumerate(c))/128
        assert der>err
        wl=1/((1-a*a)*(der+err)**2)
        wh=1/((1-b*b)*(der-err)**2)
        for x in ((1-m)/2,(1+m)/2):
            out.append((x,wl,wh))
    assert sum(l for x,l,h in out)<=1<=sum(h for x,l,h in out)
    return out


def moments():
    """Cumulative four moments with and without division by survival."""
    rule=gauss()
    err=F(M,N)*5000*(F(1,N)/(S/20))**16/(17*comb(16,8)**2)
    assert err<F(1,10*W)
    lower=[F(0)]*8
    upper=[F(0)]*8
    data=[(0,)*8]
    zerr=F(1,1<<130)
    # Round every contribution at scale 2^135 to control denominator growth.
    base=1<<135
    for i in range(M):
        for x,wl,wh in rule:
            y=(i+x)/N/S
            a,b,c,d=phi(y)
            l,h=y-zerr,y+zerr
            # Endpoints vary by at most zerr for both Phi and phi.
            pl,ph=c-zerr,d+zerr
            ql=2*(1-b-zerr+l*pl)
            qh=2*(1-a+zerr+h*ph)
            assert min(l,pl,ql)>0
            for j,k in enumerate([-1,0,1,3]):
                low=wl*2*S**(k-1)*l**(k+2)*pl/N
                high=wh*2*S**(k-1)*h**(k+2)*ph/N
                lower[j]+=floor(base*low/qh)
                upper[j]+=ceil(base*high/ql)
                lower[j+4]+=floor(base*low)
                upper[j+4]+=ceil(base*high)
        data.append(tuple(approx(l/base-err,h/base+err) for l,h in zip(lower,upper)))
    return data


def table():
    """Lower chords of L, interpolating integer knots at scale W."""
    count=1024
    t=0
    xlist=[0]
    ylist=[0]
    prev=0
    edge=nlog(normal(F(8))[0])[1]
    for k in range(7*count,-7*count-1,-1):
        z=F(k,count)
        p,q,c,d=normal(z)
        low,high=nlog(q)[0],nlog(p)[1]
        x=low*W//D
        assert x>xlist[-1] and x*D>=W*edge
        if prev:
            t+=prev+low
        prev=low
        # Trapezoid excess on [z,7] <= r(z)/(8*count^2).
        y=(z*F(low if z>=0 else high,D)+F(t,2*count*D)
           -F(d,8*p*count**2)-8*(F(high,D)-F(x,W)))
        m=floor(W*y)
        assert abs(m-ylist[-1])<=9*(x-xlist[-1])
        xlist.append(x)
        ylist.append(m)
    assert xlist[-1]>27*W
    def chord(x):
        i=bisect_right(xlist,x)-1
        dx=xlist[i+1]-xlist[i]
        return ylist[i]+(x-xlist[i])*(ylist[i+1]-ylist[i])//dx
    return chord


def row(i,qq,tt,mom,rad,lower):
    """Corner values. lambda error <= 1000/W, second primitive <= 200/W."""
    num,den=BETA.as_integer_ratio()
    inv=den-num
    cutoff=mom[i]
    p=48*N**4
    base=W*W-(W+tt)*qq
    out=[]
    for j,(prob,A) in enumerate(rad):
        low=mom[min(i,abs(N-j))]
        high=mom[min(i,N+j)]
        a,b,c,d,e,f,g,h=(v-u for u,v in zip(low,high))
        if not j:
            k=low[1]
        else:
            k=((2*N*j*b+(N*N-j*j)*a-N*N*c)//(4*N*j)
               +(low[1] if j<N else 0))
        hazard=(inv*tt*prob+num*k*W)//(den*W)
        x=max(0,hazard-1000)
        y=hazard+1000
        assert x<y<27*W
        l0=-3*(N*N-j*j)**2
        l1=8*N*(N**3+j**3)
        l2=-6*N*N*(N*N+j*j)
        l3=N**4
        l4=16*N*min(j,N)**3
        top=(l0*a+l1*b+l2*c+l3*d+l4*low[1])//p
        hit=(l0*e+l1*f+l2*g+l3*h+l4*low[5])//p
        B=(inv*A*base+num*W*(hit*W-qq*top))//(den*W*W)
        out.append((x,y,lower(x),lower(y),B))
    return out


def certify():
    print("Clock score interpolation",flush=True)
    lower=table()
    print("Radial and time endpoints",flush=True)
    rad=[radius(j) for j in range(NR+1)]
    surv=[quantile(i) for i in range(M+1)]
    print("Gauss enclosures for the eight moments",flush=True)
    mom=moments()
    for i,((q,t),v) in enumerate(zip(surv,mom)):
        assert abs(v[1]-t)<=2 and abs(v[5]+q-W)<=2
        assert 0<=q<=W and 0<=t<27*W
    print("Checked time and radius moments",M,NR,flush=True)
    prev=row(0,W,0,mom,rad,lower)
    total=0
    volumes=[j**3-(j-1)**3 for j in range(1,NR+1)]
    for i in range(1,M+1):
        q,t=surv[i]
        qdiff=surv[i-1][0]-q
        cur=row(i,q,t,mom,rad,lower)
        for j in range(1,NR+1):
            x,_,l,_,b01=prev[j]
            _,y,_,h,b10=cur[j-1]
            dx=y-x
            slope=h-l
            intercept=l*y-h*x
            assert dx>0 and abs(slope)<=10*dx and abs(intercept)<=500*W*dx
            first=cur[j][4]-b10-b01+prev[j-1][4]
            mass=volumes[j-1]*qdiff//(3*N**3)
            assert -800<=first<=27*mass+1000
            total+=(mass*intercept+first*W*slope)//(W*dx)-10000
        prev=cur
        if i%288==0:
            print("Completed time intervals",i,flush=True)
    q,t=surv[-1]
    assert 25*W<=t-1 and t+1<=27*W and (q+1)*10**10<W
    tail=ceil(F(27**2+2*27+2,3)*(q+1))
    result=F(total-tail,W)
    print("Rectangles",M*NR,"lower integral times 10^15",floor(result*10**15),flush=True)
    assert result>0
    target=8*(36*PL)**2*(result/S)**6
    a,b=0,6*10**12
    assert F(b,10**12)**6>target
    while b-a>1:
        m=(a+b)//2
        if F(m,10**12)**6<target:
            a=m
        else:
            b=m
    print("Full density times 10^12 rounded down",a,flush=True)
    assert F(a,10**12)**6<target<=F(b,10**12)**6 and a>5172000000000


if __name__=="__main__":
    certify()
