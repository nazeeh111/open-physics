"""Integer lower certificate for the improved Gaussian winner score in offsets.tex.

Run with Python 3.11+ and assertions enabled. Floating point only proposes
an inverse-normal test point. Its validity is checked with integers.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, isqrt
from statistics import NormalDist

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

S = Q(159,500)
NR = 500                        # radial panels per unit
END = Q(14,5)
U = 1 << 110                    # interval endpoints divided by U
W = 1 << 224                    # working scale for Gaussian series
DEPTH = 400


def ceildiv(a,b):
    assert b>0
    return -((-a)//b)


def down(q):
    return (q.numerator*U)//q.denominator


def up(q):
    return -down(-q)


def atan_inv(m):
    s = sum(Q((-1)**k,(2*k+1)*m**(2*k+1)) for k in range(52))
    return s,s+Q(1,105*m**105)


a,b = atan_inv(5)
c,d = atan_inv(239)
PL,PH = 16*a-4*d,16*b-4*c
C = isqrt((W*W*PH.denominator)//(2*PH.numerator))
assert 2*PH*C*C <= W*W <= 2*PL*(C+1)**2
ROOT = isqrt(2*U**2)
assert Q(7,5)**2<2
assert PH < Q(22,7)
assert Q(3,4)*Q(1773,1000)+Q(1,10)-Q(1,21)+Q(1,72)<Q(14,10)
assert PH < Q(1773,1000)**2


@cache
def normal(x):
    """Bounds for Phi(x), phi(x). Use two positive series at scale W."""
    if x<0:
        a,b,c,d = normal(-x)
        return U-b,U-a,c,d
    assert 0<=x<=12
    y = x*x
    v,z = y.numerator,y.denominator
    # A: sum x^(2k)/(2k+1)!!, B: exp(x^2/2).
    al=ah=bl=bh=0
    l=h=p=q=W
    for k in range(DEPTH):
        al+=l
        ah+=h
        bl+=p
        bh+=q
        i=z*(2*k+3)
        j=i-z
        l,h=l*v//i,ceildiv(h*v,i)
        p,q=p*v//j,ceildiv(q*v,j)
    assert y<DEPTH
    ah+=2*h
    bh+=2*q
    # Phi(x) = 1/2 + x A / (sqrt(2*pi) B).
    fl=U//2+(U*x.numerator*C*al)//(x.denominator*W*bh)
    fh=U//2+ceildiv(U*x.numerator*(C+1)*ah,x.denominator*W*bl)
    pl=U*C//bh
    ph=ceildiv(U*(C+1),bl)
    assert U//2<=fl<=min(U,fh) and 0<=pl<=ph
    return fl,min(U,fh),pl,ph


def neglog(q):
    """Enclose -log(q/U) by a range-reduced atanh series."""
    assert 0<q<=U
    def partial(a,b):
        assert 0<=3*a<=b
        low=high=0
        xl=a*U//b
        xh=ceildiv(a*U,b)
        l,h=xl,xh
        for i in range(1,90,2):
            low+=l//i
            high+=ceildiv(h,i)
            l=l*xl*xl//(U*U)
            h=ceildiv(h*xh*xh,U*U)
        assert 3*U < 91*3**91
        return 2*low,2*high+1
    k=U.bit_length()-q.bit_length()
    if q<<k>U:
        k-=1
    p=q<<k
    assert U//2<=p<=U
    l,h=partial(U-p,U+p)
    r,s=partial(1,3)
    return l+k*r,h+k*s


def ladder(step,n):
    """Enclose exp(-j/step) for all integers j in [0,n]."""
    t=sum(Q((-1)**k,step**k*factorial(k)) for k in range(13))
    a=down(t-Q(1,step**13*factorial(13)))
    b=up(t)
    l,h=U,U
    out=[(l,h)]
    for _ in range(n):
        l,h=l*a//U,ceildiv(h*b,U)
        out.append((l,h))
    return out


COARSE=ladder(256,40*256)
FINE=ladder(1<<20,4095)


def power(logarithm,p,upper):
    """Directed bound on exp(-logarithm/p), with both arguments at scale U."""
    if logarithm>=40*p:
        return COARSE[-1][1] if upper else 0
    assert logarithm>=0 and p>0
    z=(logarithm<<20)//p
    r=(logarithm<<20)-z*p
    if upper:
        a,b=COARSE[z>>12][1],FINE[z&4095][1]
        k=r*(U>>20)//p
        return ceildiv(a*b*(2*U*(U-k)+k*k),2*U**3)
    a,b=COARSE[z>>12][0],FINE[z&4095][0]
    k=ceildiv(r*(U>>20),p)
    return a*b*(U-k)//(U*U)


def legendre():
    """Rational brackets for the ten nodes and weights of Gauss-Legendre."""
    coef=[1]
    prev=[0]
    for i in range(1,11):
        t=[0]+[(2*i-1)*x for x in coef]
        for k,x in enumerate(prev):
            t[k]-=(i-1)*x
        prev,coef=coef,[Q(x,i) for x in t]
    assert len(coef)==11 and all(c==0 for c in coef[1::2])
    def poly(x):
        return sum(c*x**j for j,c in enumerate(coef))
    bracket=[Q(0),Q(1,5),Q(1,2),Q(3,4),Q(23,25),Q(1)]
    result=[]
    for left,right in zip(bracket,bracket[1:]):
        assert poly(left)*poly(right)<0
        sign=poly(left)>0
        for _ in range(80):
            mid=(left+right)/2
            if (poly(mid)>0)==sign:
                left=mid
            else:
                right=mid
        assert poly(left)*poly(right)<0
        mid=(left+right)/2
        derivative=abs(sum(j*c*mid**(j-1) for j,c in enumerate(coef) if j))
        err=(right-left)*sum(abs(j*(j-1)*c) for j,c in enumerate(coef))
        assert derivative>err
        wl=2/((1-left**2)*(derivative+err)**2)
        wh=2/((1-right**2)*(derivative-err)**2)
        for sign in [1,-1]:
            result.append((sign*mid,wl,wh))
    assert sum(v[1] for v in result)<=2<=sum(v[2] for v in result)
    return result


def nodes():
    rule=legendre()
    result=[]
    for j in range(8):
        count=ceildiv(4*(j+2),3)
        assert 4*(j+2)<=3*count
        for k in range(count):
            for x,wl,wh in rule:
                t=j+(k+(1+x)/2)/count
                # Root uncertainty is < 2^-80 and |Phi'| < 1.
                l,h,_,_=normal(t)
                l-=U>>80
                h+=U>>80
                a,b=neglog(h)[0],neglog(l)[1]
                c,d=neglog(U-l)[0],neglog(U-h)[1]
                result.append((down(wl/(2*count)),up(wh/(2*count)),a,b,c,d))
    assert len(result)==610
    return result


# Quadrature remainder and upper-tail truncation.
ERROR=Q(32)*Q(3,2)**19/(20*21*comb(20,10)**2)
assert ERROR<Q(5,10**9)
assert normal(Q(8))[3]*10**13<U
FERR=up(ERROR+Q(1,10**13))
INV=NormalDist().inv_cdf


def profile(l,h,table):
    """Lower bound for the improved concave profile at every mass in [l,h]."""
    assert 0<l<=h<U and (2*l>=U or 2*h<=U)
    high=2*l>=U
    if high:
        l,h=U-h,U-l
    total=0
    if not high:
        for wl,wh,a,b,c,d in table:
            total+=wl*max(0,U-power(a,h,True)-power(c,h,True))
        return max(0,total*l//(U**2)-FERR)
    for wl,wh,a,b,c,d in table:
        total+=wh*(U-power(b,l,False)-power(d,l,False))
    f_upper=ceildiv(total*h,U**2)+FERR
    # The inverse-normal routine only proposes this rational. The integer
    # interval for Phi verifies it independently before it is used.
    z=Q(int(INV(1-l/U)*10**11)+2,10**11)
    a,b,c,d=normal(z)
    assert z>=0 and a>=U-l
    return max(0,ROOT*c//U-f_upper)


def radial(r):
    """Bounds for q(r) and a primitive of r^2 q(r), at scale U."""
    if r==0:
        a,b,c,d=normal(1/S)
        return 2*a-U-up(2*Q(d,U)/S),2*b-U-down(2*Q(c,U)/S),0,0
    pl=ph=Q(0)
    al=ah=Q(1,3)
    def bounds(coef,l,h):
        return (coef*l,coef*h) if coef>=0 else (coef*h,coef*l)
    for e in [1,-1]:
        x=(r-e)/S
        a,b,c,d=normal(x)
        lo,hi=Q(U-b,U),Q(U-a,U)
        low,upp=Q(c,U),Q(d,U)
        l,h=bounds(e,lo,hi)
        m,n=bounds(-e*S/r,low,upp)
        pl+=l+m
        ph+=h+n
        l,h=bounds(e*(r**3-e)/3,lo,hi)
        m,n=bounds(-e*S*(r*r+e*r+1-S*S)/3,low,upp)
        al+=l+m
        ah+=h+n
    return down(pl),up(ph),down(al),up(ah)


def integrate():
    table=nodes()
    print("Gaussian nodes",len(table),"clock error below 5.001e-9",flush=True)
    a,b,c,d=radial(Q(0))
    f=profile(a,b,table)
    total=0
    assert (END*NR).denominator==1
    n=int(END*NR)
    for j in range(1,n+1):
        e,g,h,i=radial(Q(j,NR))
        assert 0<e<=g<a<=b<U
        y=profile(e,g,table)
        # Integrate the chord in q exactly with downward endpoint weights.
        num=j**3-(j-1)**3
        den=3*NR**3
        l=((h-d)*den-num*g)*U//((b-e)*den)
        r=(num*a-(i-c)*den)*U//((b-e)*den)
        assert l>=0 and r>=0
        total+=f*l+y*r
        a,b,c,d=e,g,h,i
        f=y
    print("Radial panels",n,"cutoff",END,flush=True)
    return Q(total,U*U)


def run():
    # phi(8) is enough for the inner tail. The radial tail is dropped.
    value=integrate()
    print("Radial integral x10^12 down",value*10**12//1,flush=True)
    target=8*(36*PL)**2*(value/S)**6
    a,b=0,6*10**12
    assert Q(b,10**12)**6>target
    while b-a>1:
        c=(a+b)//2
        if Q(c,10**12)**6<target:
            a=c
        else:
            b=c
    assert Q(a,10**12)**6<target<=Q(b,10**12)**6
    print("Full perimeter x10^12 down",a,flush=True)
    assert a>=5111022366888


if __name__=="__main__":
    run()
