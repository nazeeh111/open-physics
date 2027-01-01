"""All local and final numerical inequalities for the cubic flux test."""
from math import isqrt
from fractions import Fraction as F
from collections import Counter
if not __debug__: raise RuntimeError("Use assertions")
# Nonnegative inputs, sign-aware ceil and floor.
R=10**12
h=12*R//100
p=515*R//10
l=4*R
k=48*R//100
eta=108*R//1000
phi=4*R//10
c=14*R//10
u=273*R//1000
w=817*R//1000
m=409*R//1000
cap=(3*R**3+2*h*h-1)//(2*h*h)
def up(a,b):
    return -((-a*b)//R)
def divup(a,b):
    return -((-a*R)//b)
def sr(a):
    assert a>=0
    return isqrt(a*R)+1

def G(t,x,d):
    # max of (10-d)Y² -10(Y-x)_+², with 0<=Y<=1/t
    if d>=10*R:return 0
    if d>0 and 10*x*t<=d*R:
        return divup(10*up(up(x,x),10*R-d),d)
    assert t>0
    # Subtracted square: the factor 1-Xt must be rounded DOWN.
    y=max(0,R-up(x,t))
    return divup(divup((10*R-d)-10*(y*y//R),t),t)

def bound(s,S,t,T,q,Q):
    top=up(S,up(T,T))
    e=up(R-s,up(T,T))
    a=sr(S)
    b=up(a,T)
    d=up(u,b)+sr(2*R+(10*top+26)//27)
    L=up(d,b)
    A=up(a,d)
    base=sr(up(12*R//5,S))
    B=up(base,d)
    # lower bound on the quadratic charge
    cost=up(m*4,L)+(5*top+2)//3+(3*e+1)//2
    D=eta+(q//2-cost)*k//R
    x=(3*(sr(up(R-s,Q))+(up(w,A)+2)//3+(10*up(S,T)+8)//9)+9)//10
    if t==0 and D<=0:return -R,0
    g=G(t,x,D)
    M=p-up(l,S)-g
    if M<=0:return M,0
    if (M*t//R)*t>=cap*R:return M,1
    # a bound valid even if M t^2 is very small
    W=(R+sr(R-((M*t//R)*t//cap))+1)//2
    U=R+(top+2)//3+up(m,L)+divup(3*up(phi,sr(W)),h)
    direct=sr(up(R-s,(16*Q+14)//15))
    axial=sr(up(R-s,4*U+up(c,e)))
    return M-up(B+min(direct,axial),B+min(direct,axial)),2 if direct<axial else 3

def verify():
    stack=[(0,R,0,2*R,0,80*R,0)]
    stats=Counter();depth=0;least=100*R
    while stack:
        s,S,t,T,q,Q,level=stack.pop()
        val,mode=bound(s,S,t,T,q,Q)
        if val>=0:
            stats[mode]+=1; depth=max(level,depth)
            least=min(least,val)
            continue
        if level>100:raise ValueError([v/R for v in (s,S,t,T,q,Q,val)],mode)
        # Affine costs are most sensitive to q and t near zero.
        weights=((S-s)*R//(R//12+min(s,R-S)),(T-t)*R//(R//16+t),(Q-q)*R//(R//8+q))
        i=max(range(3),key=weights.__getitem__)
        a=[s,S,t,T,q,Q,level+1]
        j=2*i;mid=(a[j]+a[j+1])//2
        assert a[j]<mid<a[j+1]
        r=a.copy();r[j]=mid;a[j+1]=mid
        stack.append(tuple(r));stack.append(tuple(a))
    assert min(stats[1],stats[2],stats[3],least)>0
    print('leaves',sum(stats.values()),dict(stats),'depth',depth,'least',least)

def qroot(x):
    den=10**10
    assert 0<=x<=1
    target=x.numerator**3*den**5//x.denominator**3
    lo,hi=0,den+1
    while hi-lo>1:
        i=(lo+hi)//2
        if i**5>target:hi=i
        else:lo=i
    y=F(hi,den)
    assert y**5>=x**3
    return y


def moment():
    # Lambda_min = x.  Bound tr R^2 by the Gram lemma and trace/cap.
    def tr2(x):
        y=min(F(3,5),1-2*x)
        return min(F(1,2),x*x+y*y+(1-x-y)**2)
    assert tr2(F(1,10))/3 <= F(phi,R)**2
    peak=F(0)
    for i in range(200):
        lo=F(i,2000);hi=F(i+1,2000)
        a=(tr2(lo)-lo*lo)/2
        b=hi*hi
        assert 0<b<a
        peak=max(peak,sum(qroot(a+(b-a)*F(2*j+1,64)**2) for j in range(32))/32)
    assert peak**5<F(phi,R)**6
    print("moment upper times 10^10",-(-peak*10**10//1))


def constants():
    assert (h,p,l,k,eta,phi,c,u,w,m)==tuple(R*F(x) for x in
            ('.12','51.5','4','.48','.108','.4','1.4','.273','.817','.409'))
    assert w*w*3>=2*R**2 and m*m*6>=R**2 and 4*m>=2*w and 27*u*u>=2*R**2
    assert cap*2*h*h>=3*R**3
    # Exterior ranges z>=4 or (z<=4 and q>=80).
    Z=4
    a=F(p-l,R)
    # L(z)/z decreases. This bounds L(z) on [0,4] as well.
    ratio=F(u,R)+F(7, 5)
    assert F(7,5)**2 >= F(2,Z)+F(10,27)
    assert (F(cap,R)+10)/Z+F(k,R)*(F(5,3)+2*F(w,R)*ratio)<a
    assert 4*(1+F(4,3)+F(m,R)*4*ratio+10)+4*F(c,R)<F(16,15)*80
    assert F(eta,R)+F(k,R)*(40-Z*(F(5,3)+2*F(w,R)*ratio))>=10


def final():
    d=F(201,10000)
    H=F(h,R)
    m1=F(36,35)*H
    m2=F(6,5)*H**2
    C=10-F(5*k+eta,R)
    assert C>0 and (2+2*H)**2<8
    assert F('1.733')**2>3 and F('.839')**2>F(19,27)
    A=F(3*l,R)-C*(m2+(2+2*H)*F('1.733')*(F(u,R)+F('.839'))*m1)
    B2=C**2*(2+H)**2*F(3,2)*(1+d)*m1*m2
    M=C*(F(3,5)-F(3,2)*(1+d)*m1+m2/2)-3*F(p,R)*d
    assert A>F(787,100)
    gap=M-B2/(4*A)
    assert gap>F(13,1000)
    pi=16*sum(F((-1)**i,(2*i+1)*5**(2*i+1)) for i in range(4))-F(4,239)
    assert 36*pi*(1+d)**3>F(4933,1000)**3
    print('global separation times 10^10 down',gap*10**10//1)
    print('relative gain',d,'full density greater than 4.933')


if __name__=='__main__':
    constants()
    moment()
    verify()
    final()
