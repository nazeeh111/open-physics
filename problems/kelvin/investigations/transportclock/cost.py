"""Enclose the mean dilation of the radial Gaussian transport.

Integer endpoints are at scale U in normal and moment calls. Floating
point only proposes radii. Acceptance uses the two CDF inequalities.
"""
from fractions import Fraction as F
from math import erfc, exp, pi, sqrt, isqrt
from bisect import bisect_left
from free import table
from verify import U, n, scale, moments, normal, quantile, linear

if not __debug__:
    raise RuntimeError("Use assertions")

NR=600
END=F(13,2)
ANG=48
C=10**12
L=10**16


def bracket(prob):
    """Two rational test points bracketing the inverse chi-three CDF."""
    p,q=prob
    assert 0<p<=q<U
    target=(2*U-p-q)/(2*U)
    a,b=0.,9.
    for _ in range(54):
        x=(a+b)/2
        if erfc(x/sqrt(2))+sqrt(2/pi)*x*exp(-x*x/2)>target:
            a=x
        else:
            b=x
    m=round((a+b)*C/2)
    for eps in (100,10000,1000000,100000000):
        lo,hi=F(m-eps,C),F(m+eps,C)
        assert 0<lo<hi<10
        left,right=moments(lo),moments(hi)
        if left[2][1]<p and q<right[2][0]:
            return lo,hi,left,right
    raise ArithmeticError(prob)


def coeffs(A):
    z=[None]
    for i in range(1,n):
        x,err=quantile(i)
        z.append((x,x+F(6,2**79),err))
    q=[F(0)]+[F(sum(col),scale) for col in zip(*A)]
    assert min(q[1:])>0
    w=[(0,0)]*(n+1)
    for i in range(n-1,0,-1):
        x,y,_=z[i]
        h=(normal(y)[2],normal(x)[3])
        w[i]=linear([F(1),q[i+1]-q[i]],[w[i+1],h])
    m0=[(0,0)]*(n+1)
    m1=m0.copy()
    for i in range(1,n):
        x,y,err=z[i]
        c=q[i]-q[i+1]
        m0[i+1]=linear([F(1),c*F(i,n)],[m0[i],(U,U)])
        a,b=linear([F(1),-x**4/2],[moments(x)[3],normal(x)[2:]])
        assert y<=6
        m1[i+1]=linear([F(1),c],[m1[i],(a,b+6*err)])
    print("column range",min(q[1:]),max(q),flush=True)
    return z,q,w,m0,m1


def node(v,data):
    z,q,w,m0,m1=data
    i=1+bisect_left([p[0] for p in z[1:]],v)
    assert (i==n or v<z[i][0]) and (i==1 or z[i-1][1]<v)
    a=moments(v)
    p=linear([q[i],F(1),2*v**3/3],[a[2],m0[i],w[i]])
    first=linear([q[i],F(1),v**4/2],[a[3],m1[i],w[i]])
    r=linear([q[i],F(1)],[normal(v)[2:],w[i]])
    lo,hi,left,right=bracket(p)
    phi=(normal(hi)[2],normal(lo)[3])
    end=linear([2*v*lo*lo,],[phi])[0],linear([2*v*hi*hi,],[phi])[1]
    assert 0<r[0]<=r[1]
    return dict(v=v,p=p,first=first,r=r,x=lo,y=hi,phi=phi,
                end=end,mx=(left[3][0],right[3][1]),
                inv=(left[1][0],right[1][1]),m4=left[4][0])


def angular(k):
    """Upper value of the angle integral at ratio k/C, times L."""
    d=3*ANG*ANG*C*C
    out=0
    for j in range(ANG):
        b=d+(k*k-C*C)*(3*j*j+3*j+1)
        out+=isqrt(L*L*b//d)+1
    return F(out,L*ANG)


def upper(a,b):
    v,w=a["v"],b["v"]
    x,y=a["x"],b["y"]
    def inc(key):
        p,q=a[key]
        r,s=b[key]
        assert r>q
        return F(r-q,U),F(s-p,U)
    l,m=inc("p")
    i,j=inc("first")
    _,h=inc("mx")
    c,d=inc("inv")
    trace=(F(b["end"][1]-a["end"][0],U)+j*h/l+m*(w-v)*(y-x)/4)
    beta_l=i*c/m-m*(w-v)*(1/x-1/y)/4
    beta_h=j*d/l
    t=x**3*b["phi"][0]/(w**3*a["r"][1])
    u=y**3*a["phi"][1]/(v**3*b["r"][0])
    ll,hh=int(C*t),int(C*u)+1
    assert 0<=ll<hh
    f,g=angular(ll),angular(hh)
    slope=(g-f)*C/(hh-ll)
    assert slope>=0
    delta=f-slope*(2+F(ll,C))
    val=trace*slope+delta*(beta_h if delta>0 else beta_l)
    return 1+(val*L)//1


def bound():
    data=coeffs(table())
    a=node(F(1,NR),data)
    small=F(a["end"][1]+a["v"]*a["y"]*a["p"][1],U)
    total=0
    last=int(END*NR)
    for j in range(2,last+1):
        b=node(F(j,NR),data)
        total+=upper(a,b)
        a=b
        if j%1000==0:
            print("radius node",j,"partial upper sum x10^12",-(-total*C//L),flush=True)
    large=(max(data[1])*(3*U-moments(END)[4][0])+3*U-a["m4"])/(2*U)
    cost=F(total,L)+small+large
    print("radial intervals",last-1,"angular intervals",ANG)
    print("small and large ends x10^12 up",-(-small*C//1),-(-large*C//1))
    print("cost x10^12 up",-(-cost*C//1))
    assert 1<cost<=F(1024125381010,10**12)
    return cost


if __name__=="__main__":
    bound()

