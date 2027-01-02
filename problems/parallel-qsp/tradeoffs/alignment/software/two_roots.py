"""Diagnostic two-site generators and stationary tests on [-1,1].

Decimal comparisons at 82-digit precision are diagnostics, not intervals.
This script has no third-party dependencies. Supply --strong for the earlier
constants and --relative for the proportional restriction L <= loss * Z/u.
Omit --m for the effective-budget problem. Without arguments it runs a
small regression suite, including integer marker enumeration for small n.
"""
from argparse import ArgumentParser
from decimal import Decimal as D, localcontext
from functools import lru_cache

ONE = D(1)
ZERO = D(0)
INF = D("Infinity")
TOL = D("1e-50")


def need(ok, message):
    if not ok:
        raise ArithmeticError(message)


def tanh(x):
    u = (2*x).exp()
    return (u-1)/(u+1)


def example(n, k, u, loss, m=None, relative=False, strong=False):
    """Return j markers at y and n-j background roots at a+i sqrt(I)."""
    u, loss = D(u), D(loss)
    if not (n >= k >= 2 and 0 < u <= n and loss >= 0 and
            (m is None or 1 <= m <= min(k,u))):
        raise ValueError("infeasible n,k,m,u or loss")
    S = min(D(k),(n*u).sqrt())
    d = k//2
    r = d if m is None else min(d,m)
    T = (1+(u/k if m is None else min((n*u).sqrt(),u+k)/m)).ln()
    hkr = D(r)*(1-D(r)/k)
    eps = hkr*(D(9)/16 if m is None else 2) if strong else (
        hkr*(D(5)/12 if m is None else D(4).ln()))
    threshold = 10 if strong else 14
    if ((not relative and (u>=D(k)/2 if strong else (m is None or S<=2*u)))
            or (not strong and u<=D(n)/2 and (m is None or S<=2*u))):
        eps = ZERO
    z0 = max(1, int(min(r,loss/T)))
    j = max((z0,min(r,z0+1)),key=lambda i:(1-D(i)/k)*min(loss,i*T))
    target = (1-D(j)/k)*min(loss,j*T)
    def pure():
        return ("pure",0,ZERO,1+(D(n)/u).sqrt(),ZERO,ZERO,target,eps)
    if not loss or (strong and m is None and u<D(k)/2):
        return pure()
    if m is not None and S>threshold*u:
        j=m
        N=n-j
        g=D(1)/2 if strong else D(5)/6
        b=min(loss/j-D(1)/4,(1+g*S/j).ln())
        if b<=0:
            return pure()
        y=-1-2/(b.exp()-1)
        R=(N/(u-D(j)/4)).sqrt()-1
        a=(D(2)/5 if strong else ONE/2)*S*(1+R*R)/N
        return "far",j,y,a,R*R-a*a,b*j,target,eps
    N=n-j
    s,h=D(N)/j,u/j
    share=ONE/4 if strong else min(ONE/4,h/2)
    r0=(s/(h-share)).sqrt()-1
    v=min(T,(1+3*h).ln()) if strong else (T if m is None else min(T,(4*h).ln()))
    if not relative or (not strong and u<=D(n)/2):
        b=min(loss/j,v)
    elif strong:
        Rv=max(r0,tanh(v/(2*s)))
        rho=(D(j)/4+N/(1+Rv)**2)/u
        b=min(rho*loss/j,v)
    else:
        C=D(5)/12 if m is None else D(4).ln()
        b=min(T,loss/j)-C
        if b<=0:
            return pure()
    R=max(r0,tanh(b/(2*s)))
    mode="rotate" if R==r0 else "real"
    if not strong and u<=D(n)/2 and R>r0:
        # Increase marker contribution while preserving the full maximum.
        share=h-s/(1+R)**2
        need(share<=((1+(-b).exp())/2)**2+TOL,"marker budget")
        mode="inward"
    elif share<ONE/4:
        mode="small"
    y=ONE-ONE/share.sqrt()
    a=(1+R*R)*tanh(b/s)/2
    if mode in {"real","inward"} or abs(R-a)<D("1e-70"):
        a=R
    return mode,j,y,a,R*R-a*a,b*j,target,eps


def audit(n,k,u,loss,m=None,relative=False,strong=False,verbose=False):
    u,loss=D(u),D(loss)
    mode,j,y,a,I,expected,target,eps=example(n,k,u,loss,m,relative,strong)
    N=n-j
    need(I>=0 and y<=0 and a>0,"invalid generated root")
    Z=j/(1+abs(y))**2+N/(1+(a*a+I).sqrt())**2
    need(Z<=u+TOL,"effective budget")
    @lru_cache(None)
    def peak(i,bg):
        # d(log |P|)/dx = i/(x-y) + bg*(x-a)/((x-a)^2+I).
        c=2*i*a+bg*(a+y)
        disc=c*c-4*(i+bg)*(i*(a*a+I)+bg*a*y)
        xs=[-ONE,ONE]
        if disc>=0 and i+bg:
            xs.extend((c+sign*disc.sqrt())/(2*(i+bg)) for sign in (-1,1))
        def score(x):
            if (i and x==y) or (bg and x==a and not I):
                return -INF
            return ((i*abs(x-y).ln() if i else ZERO)+
                    (bg*((x-a)**2+I).ln()/2 if bg else ZERO))
        tests=[(score(x),x) for x in xs if -1<=x<=1]
        return max(tests),tests
    (full,x),tests=peak(j,N)
    L=j*peak(1,0)[0][0]+N*peak(0,1)[0][0]-full
    need(abs(L-expected)<TOL,"actual loss")
    need(L<=loss*(Z/u if relative else ONE)+TOL,"loss cap")
    q,w=divmod(n,k)
    # At marker fraction p the normalized log norm per slot is convex
    # in p, as a maximum of affine functions. The first marker increment
    # is smallest for large slots. Every second or later increment costs
    # at least the first in a small slot, by monotonicity of secants.
    # Thus one marker per largest slot minimizes. Compare all counts
    # independently by a dynamic program for small n.
    h=min(w,j)
    val=(h*peak(1,q)[0][0]+(j-h)*peak(1,q-1)[0][0]
         +(n-j*q-h)*peak(0,1)[0][0]-full)
    need(val+eps+TOL>=target,"lower bound")
    if mode not in {"far","pure"}:
        need(abs(val-(n-j*q-h)*L/N)<TOL,"exact pure degree formula")
    if n<=160 and k<=30:
        choices={0:ZERO}
        for idx in range(k):
            size=q+(idx<w)
            following={}
            for used,price in choices.items():
                for z in range(min(size,j-used)+1):
                    score=price+peak(z,size-z)[0][0]
                    following[used+z]=min(following.get(used+z,INF),score)
            choices=following
        need(abs(choices[j]-full-val)<TOL,"enumerated optimum")
    if verbose:
        print("mode",mode,"marker multiplicity",j,"background multiplicity",N)
        for key,v in [("y",y),("Re z",a),("Im z squared",I),("Z",Z),
                     ("L",L),("log K",val),("target",target),("error",eps)]:
            print(key,format(v,".24g"))
        print("endpoint and stationary log ratios relative to the full norm")
        for score,t in sorted(tests,key=lambda pair:pair[1]):
            print(format(t,".24g"),format(score-full,".12g"))
    return mode,val-target

def main():
    arg=ArgumentParser(description=__doc__)
    arg.add_argument("n",nargs="?",type=int)
    arg.add_argument("k",nargs="?",type=int)
    arg.add_argument("u",nargs="?",type=D)
    arg.add_argument("loss",nargs="?",type=D,default=INF)
    arg.add_argument("--m",type=int)
    arg.add_argument("--strong",action="store_true")
    arg.add_argument("--relative",action="store_true")
    a=arg.parse_args()
    if a.n is not None:
        if a.k is None or a.u is None:
            arg.error("supply n k u [loss]")
        audit(a.n,a.k,a.u,a.loss,a.m,a.relative,a.strong,True)
        return
    cases=[
        (2,2,1,None),(3,3,3,1),(5,4,5,2),(15,7,8,3),
        (41,9,5,3),(60,8,6,None),(33,3,3,1),(50,13,9,8),
        (75,21,1,1),(112,27,2,2),(7,5,"0.001",None),
        (8,8,4,4),(8,8,4,None),(9,9,"4.49999",None),(120,9,"0.00000001",None),
        (500,15,1,1),(197,15,1,1),(196,15,1,1),(1000,14,1,1),
        (500,41,2,1),(16000,150,3,3),(1000000,21,18,None),
        (1<<40,300,20,17),(1<<40,16,1<<38,1)]
    for strong in (True,False):
        hits={}
        dp=0
        for n,k,u,m in cases:
            for loss in (0,"0.01","0.251","1.5","8",INF):
                for relative in (False,True):
                    mode,_=audit(n,k,u,loss,m,relative,strong)
                    hits[mode]=1+hits.get(mode,0)
                    dp+=int(n<=160 and k<=30)
        print("earlier" if strong else "revised","cases",sum(hits.values()),
              "by branch",dict(sorted(hits.items())),"count searches",dp)


if __name__=="__main__":
    with localcontext() as ctx:
        ctx.prec=82
        main()
