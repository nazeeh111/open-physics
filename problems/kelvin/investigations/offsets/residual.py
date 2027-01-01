"""Residual clock covariance and the two-cell volume obstruction.

Imports the checked integer functions normal(), neglog() and radial()
from check.py. All calculations here use rational or integer bounds.
"""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from check import U, ROOT, S, PL, PH, normal, neglog, radial, ceildiv

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

V=10**12
TAU=Q(13,10000)
P0=Q(51,100)
BETA=Q(21,10**5)
MAX=Q(75,10**6)


def floor(x):
    return x.numerator*V//x.denominator


def ceil(x):
    return -floor(-x)


@cache
def a(z):
    """Bounds on -log Phi(z), at integer scale V."""
    p,q,_,_=normal(z)
    return neglog(q)[0]*V//U,ceildiv(neglog(p)[1]*V,U)


@cache
def hazard(z):
    p,q,f,g=normal(z)
    return f*V//q,ceildiv(g*V,p)


def caps():
    # A cell or a pair of cells is maximized by the centered ball.
    assert S==Q(159,500)
    for x,k,tail in [(Q(1)/S,1,Q(19,1000)),(Q(126,100)/S,2,TAU)]:
        assert (x*S)**3>=k
        p,q,c,d=normal(x)
        assert 2*Q(U-q,U)+2*x*Q(c,U)>tail
    assert Q(normal(Q(3,100)*U/ROOT)[1],U)<P0
    assert Q(normal(Q(3)*U/(ROOT+1))[0],U)>Q(981,1000)
    assert 2*TAU<Q(1,100)
    assert Q(1414,1000)**2<2 and Q(14,1000)*2>Q(2,100)
    print("Gaussian upper masses: one cell < .981, two cells < .9987",flush=True)


def derivative():
    # On y>=4 the analytic lower bound is 1.
    # For -2.2 <= y <= 4 take 620 outward rectangles of width .01.
    assert a(Q(-22,10))[0] > 4*V
    assert 36*20*hazard(Q(4))[1] < V
    assert 5*hazard(Q(4))[1] < V//2
    assert normal(Q(4))[3]*2*36*20 < U
    starts=[0]
    running=[V]
    for j in range(400,-220,-1):
        y=Q(j,100)
        z=y-Q(1,100)
        r=hazard(y)[0]
        big=hazard(z)[1]
        D=ceil(y)+hazard(y)[1]
        t,h=a(y)[0],a(z)[1]
        assert D>0 and r*V>h*D
        low=(r*V-h*D)*V//(big*big)
        starts.append(t)
        running.append(min(running[-1],low))
    assert sorted(starts)==starts
    def hp(x):
        assert 0<=x<=4*V
        return running[bisect_right(starts,x)-1]
    print("h' lower bounds up to x=.1, .5, 1, 2, 4 x10^12",
          [hp(k) for k in [V//10,V//2,V,2*V,4*V]],flush=True)
    # Integrate the nonincreasing lower step function up to x=4.
    initial=[0]
    for j in range(1,len(starts)):
        initial.append(initial[-1]+running[j-1]*(starts[j]-starts[j-1]))
    def primitive(x):
        x=min(x,4*V)
        j=bisect_right(starts,x)-1
        return initial[j]+running[j]*(x-starts[j])
    return primitive


@cache
def time(z,d):
    l,h=a(z)
    c,e=a(z-d)
    lo,hi=l+c,h+e
    p,q=normal(z)[:2]
    s,t=normal(z-d)[:2]
    # Gamma(2) survival W(t)=(1+t)e^-t with exp(-t)=Phi(z)Phi(z-d).
    return lo,hi,(V+lo)*p*s//(U*U),ceildiv((V+hi)*q*t,U*U)


def window(j,k):
    """Interval z in [(j-1)/10, j/10], shift in [k,k+1]/100."""
    z,u=Q(j,10),Q(j-1,10)
    s,t=Q(k,100),Q(k+1,100)
    # The common time interval has exact endpoints t(z,t) and t(u,s).
    start,hi,prob0,_=time(z,t)
    lo,end,_,prob1=time(u,s)
    if prob0<=prob1:
        return None
    ratio_l=a(z)[0]*V//hi
    ratio_h=ceildiv(a(u)[1]*V,lo)
    assert 0<=ratio_l<=ratio_h
    return start,hi,end,ratio_l,ratio_h,prob0-prob1


def check_gain():
    primitive=derivative()
    smallest=None
    for k in range(3,300):
        a0=Q(k,100)*U/(ROOT+1)
        a1=Q(k+1,100)*U/ROOT
        p=Q(normal(a0)[0],U)
        q=Q(normal(a1)[1],U)
        assert q>P0 and q<=Q(99,100)
        b=ceil(1-p)
        strips=[]
        acc=0
        for j in range(50,-30,-1):
            l=window(j,k)
            if l is None:
                continue
            start,high,end,rl,rh,m=l
            lo=primitive(start*b//V)
            up=primitive(ceildiv(end*b,V))
            acc+=m*sum(n*max(0,rl-ph)*max(0,lo-pe)
                       for pe,ph,n in strips)
            strips.append((up,rh,m))
        improved=2*TAU*(1-TAU/(1-q))*Q(acc,V**4*b)
        target=min(Q(1,100)*(q-P0)**2,BETA*(q-P0),MAX,Q(15,10000)*(1-p))
        value=improved/target
        smallest=min(smallest or (value,k),(value,k))
    print("Least gain/target x10^12, shift interval",
          floor(smallest[0]),smallest[1],flush=True)
    assert smallest[0]>Q(1024,1000) and smallest[1]==20


def bump():
    # Lower estimate only on r in [0,1]. The factor p-P0 is positive
    # when used, and the interval extrema use the monotone radial mass.
    acc=0
    n=500
    l,h,_,_=radial(Q(0))
    for j in range(1,n+1):
        p,q,_,_=radial(Q(j,n))
        assert 0<p<=q<l<=h<U
        x=max(0,Q(p,U)-P0)
        gain=min(Q(1,100)*x*x,BETA*x,MAX,Q(15,10000)*(1-Q(h,U)))
        acc+=(j**3-(j-1)**3)*floor(gain)
        l,h=p,q
    v=Q(acc,3*n**3*V)
    print("Bump integral x10^12 down",floor(v),flush=True)
    # The baseline radial integral follows from check.py.
    total=Q(237648883999,V)+v
    target=8*(36*PL)**2*(total/S)**6
    l,h=0,6*V
    while h-l>1:
        mid=(l+h)//2
        if Q(mid,V)**6<target:
            l=mid
        else:
            h=mid
    assert Q(l,V)**6<target<=Q(h,V)**6
    print("Combined full perimeter x10^12 down",l,flush=True)
    assert l>=5111225676158


if __name__=="__main__":
    caps()
    check_gain()
    bump()
