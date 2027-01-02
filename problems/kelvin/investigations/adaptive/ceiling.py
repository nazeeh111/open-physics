"""All-scale upper test for Gaussian ball scores, using rational enclosures.

Run python3 -B ceiling.py with assertions enabled. The potentials are
explicit rationals. Decimal only proposes their rounded knots.
"""
from fractions import Fraction as F
from functools import cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions required")

N=64
H=2*N
Z=16*N
U=10**19
W=1<<170
S=1<<120
FACTOR=2280   # sqrt(2)*(36*pi)^(1/3)/3, rounded UP in thousandths


def ceil(a,b):
    assert b>0
    return -((-a)//b)


def down(q):
    return q.numerator//q.denominator


def up(q):
    return -down(-q)


def atan(m):
    v=sum(F((-1)**k,(2*k+1)*m**(2*k+1)) for k in range(42))
    return v,v+F(1,85*m**85)


a,b=atan(5)
c,d=atan(239)
PL,PH=16*a-4*d,16*b-4*c
CX=isqrt(down(W*W/(2*PH)))
assert 2*PH*CX*CX<=W*W<=2*PL*(CX+1)**2
assert F(FACTOR,1000)**6>8*(36*PH)**2/3**6


@cache
def normal(j):
    """Endpoints of Phi(j/H) and phi(j/H), at scale S."""
    if j<0:
        a,b,c,d=normal(-j)
        return S-b,S-a,c,d
    if j>12*H:
        l,_,_,h=normal(12*H)
        return l,S,0,h
    num=j*j
    den=H*H
    al=ah=bl=bh=0
    i=k=l=m=W
    for q in range(340):
        al+=i
        ah+=k
        bl+=l
        bh+=m
        u,v=den*(2*q+3),den*(2*q+2)
        i,k=i*num//u,ceil(k*num,u)
        l,m=l*num//v,ceil(m*num,v)
        if q*den>=num and m<=2:
            break
    assert q*den>=num
    ah+=2*k
    bh+=2*m
    return (S//2+S*j*CX*al//(H*W*bh),
            min(S,S//2+ceil(S*j*(CX+1)*ah,H*W*bl)),
            S*CX//bh,ceil(S*(CX+1),bl))


def logterm(a,b):
    assert 0<=3*a<=b
    x,y=a*S//b,ceil(a*S,b)
    u,v=x,y
    l=h=0
    for j in range(1,90,2):
        l+=u//j
        h+=ceil(v,j)
        u=u*x*x//(S*S)
        v=ceil(v*y*y,S*S)
    assert 3*S<91*3**91
    return 2*l,2*h+1


LOG2=logterm(1,3)


@cache
def nlog(q):
    """Enclose minus log(q/S) in units of 1/U."""
    assert 0<q<=S
    k=S.bit_length()-q.bit_length()
    if q<<k>S:
        k-=1
    r=q<<k
    u,v=logterm(S-r,S+r)
    return (k*LOG2[0]+u)*U//S,ceil((k*LOG2[1]+v)*U,S)


@cache
def haz(j):
    a,b,_,_=normal(j*(H//N))
    return nlog(b)[0],nlog(a)[1]


def negexp(x):
    """Enclose exp(-x/U), in the same units."""
    assert 0<=x
    if x>=50*U:
        assert F(27,10)**50>U
        return 0,1
    # Taylor at 2^-12 x. The ratio is below 1/80.
    y=x
    den=U<<12
    l=h=U
    a=b=U
    for k in range(1,10):
        a,b=a*y//(den*k),ceil(b*y,den*k)
        if k%2:
            l-=b
            h-=a
        else:
            l+=a
            h+=b
    h+=ceil(b*y,10*den)
    for _ in range(12):
        l,h=l*l//U,ceil(h*h,U)
    return l,h


def pack(row):
    return int.from_bytes(b''.join(x.to_bytes(32,'little') for x in row),'little')


def correlation(coeff,values):
    """Sliding inner products via base-2^256 integer multiplication."""
    m=len(coeff)
    n=len(values)
    assert min(coeff)>=0 and min(values)>=0
    assert min(m,n)*max(coeff)*max(values)<2**256
    val=pack(coeff[::-1])*pack(values)
    buf=val.to_bytes(32*(n+m-1),'little')
    out=[int.from_bytes(buf[32*i:32*i+32],'little') for i in range(m-1,n)]
    assert out[0]==sum(a*b for a,b in zip(coeff,values))
    assert out[-1]==sum(a*b for a,b in zip(coeff,values[-m:]))
    return out


def charges(shift,knots):
    """Majorize expected extreme value by c + sum a_i (1+s*y_i)_+^3.
    shift is the center parameter (in units of 1/1000) for the tangent.
    All returned coefficients are upper bounds in units of 1/U.
    """
    # h_j covers upper midpoint of the linear interpolant of a(z).
    hi=[ceil(haz(i)[1]+haz(i+1)[1],2) for i in range(-8*N,8*N+len(knots)-1)]
    lo=[(haz(i)[0]+haz(i+1)[0])//2 for i in range(-8*N,8*N+len(knots)-1)]
    w=[max(0,1000*H+shift*y)**3 for y in knots]
    coeff=[b-a for a,b in zip([0]+w,w)]
    B=[ceil(x,(1000*H)**3) for x in correlation(coeff,hi)]
    assert len(B)==Z
    expo=[]
    intercept=8*N*U
    for x in B:
        l,h=negexp(x)
        intercept-=l+l*x//U
        expo.append(h)
    first=correlation(expo,hi)
    second=correlation(expo,lo)[1:]+[0]
    upper=[ceil(a-b,U*N) for a,b in zip(first,second)]
    assert len(upper)==len(knots) and min(upper)>=0
    return ceil(intercept,N),upper


def mulhi(a,b,c):
    return a*(c if a>=0 else b)


def tail(r,k):
    """Upper endpoint in units 1/U of Pr[|X+sZ|>1+s*y].
    y=r/H,  s=2H/k,  1+s*y=(k+2r)/k.
    """
    R=k+2*r
    if R<=0:
        return U
    l,h,c,d=normal(-r)
    a,b,e,f=normal(-r-k)
    s=2*H
    num=(mulhi(k**3-R**3,l,h)+mulhi(s*(R**2+R*k+k*k-s*s),c,d)
         +(k**3+R**3)*b+mulhi(-s*(R**2-R*k+k*k-s*s),e,f))
    return min(U,ceil(num*U,k**3*S))


def endpoint(knots,C,k):
    # Add charges for the potential outside the central z range and in
    # the remote radial tail. 1e-9 suffices in total.
    c,coef=C
    k3=k**3
    moment=ceil(sum(a*max(k+2*r,0)**3 for a,r in zip(coef,knots)),k3)
    norm=ceil(sum(tail(r,k) for r in knots[:-1]),N)
    return c+moment+norm+U//10**9


def large():
    # sqrt(2)*(36*pi)^(1/3)/3 < 2.28.
    # H <= 3/2 log(2*pi*e*(s^2+1/5)) - log(4*pi/3).
    # For s >= 1.5, H(s) <= 4.4+3 log(s/1.5).
    assert 2*PH*F(272,100)*F(245,100)<43
    assert F(2718,1000)**19>43**5
    assert (4*PL/3)**3>F(272,100)**4
    assert F(3,2)*F(19,5)-F(4,3)<F(44,10)
    assert F(FACTOR,1000)**2*2*F(54,10)<(F(3,2)*F(5,1))**2


def guards():
    large()
    assert normal(8*H)[3]*10**15<6*S
    assert normal(9*H)[3]*10**16<S
    assert F(1001*6*83,10**16)<F(1,10**10)
    assert F(2*15**3*6,10**15)<F(1,10**10)
    assert F(35**3*6,10**15)<F(1,10**8)


def small(knots):
    """Estimate score divided by s by a single tangent at s=0."""
    assert knots[-1]==9*H and knots[0]>=-5*H
    assert N==64
    # Use a 1/128 grid for the derivative at s=0.
    M=H
    phi_lo=[normal(i)[0]*U//S for i in range(-8*M,8*M)]
    phi_hi=[ceil(normal(i+1)[1]*U,S) for i in range(-8*M,8*M)]
    count=len(knots)
    first=[nlog(normal(i)[0])[1] for i in range(-8*M,8*M+(count-1)*2)]
    second=[nlog(normal(i)[1])[0] for i in range(-8*M,8*M+(count-1)*2)]
    # z integral of Phi(z) times a(z+v)-a(z+v+dv) over [-8,8].
    pl=correlation(phi_lo,second[1:])[::2]
    ml=correlation(phi_lo,first[1:])[2::2]
    ph=correlation(phi_hi,first)[::2]
    mh=correlation(phi_hi,second)[2::2]
    assert len(ph)==count and len(mh)==count-1 and len(pl)>=count-1
    upper=0
    for j,y in enumerate(knots):
        coeff=(100*H+y)**3-(100*H)**3
        if coeff>=0:
            val=ph[j]-(mh[j] if j<len(mh) else 0)
        else:
            val=pl[j]-ml[j]
        upper+=coeff*val
    # [(1+.01 y)^3-1]/.01. Extra 1e-7 covers tails.
    gain=F(100*upper,(100*H)**3*M*U**2)
    cost=F(0)
    for y in knots[:-1]:
        x=F(y,H)
        a,b,c,d=normal(-y)
        f=3*(F(d,S)-x*F(a if x>=0 else b,S))
        cubic=max(0,(x*x-1)*F(d if abs(x)>=1 else c,S)-x**3*F(a if x>=0 else b,S))
        cost+=f*(1+F(max(0,x),100))+F(cubic,10**4)
    result=(gain+cost/N+F(1,10**7))*F(FACTOR,1000)
    print("s in (0, .01], upper x 10^9",up(result*10**9),flush=True)
    assert result<F(519681,100000)


def knots_for(j):
    """Fixed rational potential knots. Only the resulting monotone list matters."""
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec=24
        s=Decimal(j)/1000
        if j<=340:
            a=Decimal('1.277')-s*Decimal('.29')
            b=Decimal('1.666')-s*Decimal('.91')
            c=Decimal('.24')+s*Decimal('.81')
        else:
            a=max(Decimal('.78'),Decimal('1.32')-s*Decimal('.43'))
            b=Decimal('1.41')
            c=max(Decimal(0),Decimal('.55')-max(Decimal(0),s-Decimal('.46')))
        out=[]
        while True:
            arg=(Decimal(len(out))+Decimal('.5'))*b/(a*N)
            y=(arg.exp()-1).ln()/b-c
            r=round(y*H)
            if r>=9*H:
                break
            out.append(r)
        out.append(9*H)
    assert len(out)<1200 and min(out)>-10*H and out[-1]==9*H
    assert all(a<b for a,b in zip(out,out[1:]))
    return out


def band(shift,left,right):
    knots=knots_for(shift)
    C=charges(shift,knots)
    # Curvature in s for the radial potential term.
    B=ceil(sum((18*H*H+6*r*r) if r<0 else (9*H*H//4)
                for r in knots[:-1]),H*H*N)
    high=F(-1)
    count=0
    k=left
    x=F(2*H,k)
    u=F(endpoint(knots,C,k),U)
    while k>right:
        step=F(1,500) if x<F(1,2) else F(1,100)
        h=max(right,min(k-1,ceil(2*H*step.denominator*x.denominator,
                                step.numerator*x.denominator+x.numerator*step.denominator)))
        y=F(2*H,h)
        v=F(endpoint(knots,C,h),U)
        loss=B*(y-x)**2/8
        value=F(FACTOR,1000)*max((v+loss)/y,(u+loss)/x)
        high=max(high,value)
        count+=1
        k,x,u=h,y,v
    print(shift,left,right,len(knots),B,count,up(high*10**9),flush=True)
    return high


BANDS=[(20,35),(50,80),(100,125),(144,160),(178,190),(203,214),
       (225,235),(245,253),(261,268),(275,282),(289,296),(303,310),
       (317,324),(331,340),(350,361),(375,391),(416,442),(480,520),
       (580,650),(780,900),(1100,1505)]


def main():
    guards()
    small(knots_for(0))
    print("reference, left k, right k, knots, curvature, intervals, upper x 10^9",flush=True)
    k=100*2*H
    best=F(0)
    for shift,bound in BANDS:
        kl=(2*H*1000)//bound
        best=max(best,band(shift,k,kl))
        k=kl
    assert F(2*H,k)>=F(3,2)
    print("Finite bands upper x 10^9",up(best*10**9))
    assert best<F(519681,100000)


if __name__=="__main__":
    main()
