"""Floating-point search for the radial sampling law. The checkers take a fixed file."""
from pathlib import Path
import numpy as np
from math import pi
from search import gauss, score, fprime, base, train, integer_matrix
from scipy.special import gammainc,gammaincc,gammaincinv,gammainccinv
def criterion(n,nz=4,na=10):
    bounds=np.linspace(0,1,n+1)
    a=np.sqrt(2*gammaincinv(2.5,bounds)); a[-1]=10.
    cuts=np.unique(np.r_[a,np.arange(.2,4.1,.25),np.arange(4,10,.5)])
    z,wz=gauss(nz)
    t,w=gauss(na)
    v=(cuts[:-1,None]+np.diff(cuts)[:,None]*z).ravel()
    wt=(np.diff(cuts)[:,None]*wz).ravel()
    phi=lambda x:np.exp(-.5*x*x)/np.sqrt(2*pi)
    x=v[:,None]
    F=np.where(x>=a,bounds,gammainc(1.5,x*x*.5)-2*x**3/3*phi(a))
    Q=np.where(x>=a,0.,gammaincc(1.5,x*x*.5)-(1-bounds)+2*x**3/3*phi(a))
    pdf=n*np.diff(2*x**2*np.maximum(phi(x)-phi(a),0))
    mask=(v<1.55)
    D=n*np.where(mask[:,None],np.diff(F),-np.diff(Q))
    def compute(q):
        p=pdf@q
        y=np.clip(abs(D@q),1.e-200,1-1.e-15)
        x=np.sqrt(2*np.where(mask,gammaincinv(1.5,y),gammainccinv(1.5,y)))
        ax=2*x*x*phi(x)
        bt=p*v/x
        k=t[None,:]**2
        g=np.hypot(ax[:,None]*t,bt[:,None]*np.sqrt(1-k))
        C=wt@(g@w)
        u=((k/g)@w)*ax
        b=(((1-k)/g)@w)*bt
        grad=D.T@(wt*(u*(2/x-x)-b*bt/(x*ax)))+pdf.T@(wt*b*v/x)
        return C,grad
    return compute

def optimize(n,s,steps,seed,nr=52,nt=3):
    calc=criterion(n)
    r,wr,t,wt,Z,Y=base(s,n,nr,nt)
    W=wt[:,None]*wr
    def value(U):
        h=Z@U@Y
        score0=(W*score(h)).sum()
        C,d=calc(U.mean(0))
        grad=Z.T@(W*fprime(h))@Y.T
        return score0/C,(grad-(score0/(n*C))*d)/C,score0,C
    U=seed.copy()
    cost,grad,s0,C=value(U)
    assert abs(calc(np.ones(n)/n)[0]-1)<1e-6
    print('cost',n,s,cost,C,flush=True)
    for k in range(steps):
        i=np.argmax(grad,axis=1)
        d= -U.copy()
        d[np.arange(n),i]+=1
        deriv=(grad*d).sum()
        if k in (0,3,9,29,69,129,199,steps-1):
            print(k,cost,"linearization",cost+deriv,'C',C,'s0',s0,'q',U.sum(0).min(),U.sum(0).max(),flush=True)
        a=.022
        r2,g2,s02,C2=value(U+a*d)
        for it in range(5):
            df2=(g2*d).sum()
            a1=min(.6,max(1e-6,a*deriv/max(1.e-16,deriv-df2)))
            if abs(df2)<.05*deriv and r2>=cost:break
            a=a1
            r2,g2,s02,C2=value(U+a*d)
        if r2<cost:break
        U+=a*d
        cost,grad,s0,C=r2,g2,s02,C2
    return U


if __name__=="__main__":
    n,s=50,.32
    seed=train(s,n,70,23,3)
    U=optimize(n,s,101,seed,nr=52,nt=3)
    archive=np.loadtxt(Path(__file__).with_name("free.txt"),dtype=np.int64)
    cert=integer_matrix(U,False)
    print("largest integer difference on this platform",int(abs(cert-archive).max()))
    print("diagnostic quadrature only")
    for label,V in [("search",cert),("archive",archive)]:
        rate=V*1.e-9
        C,_=criterion(n,10,22)(rate.mean(0))
        r,wr,t,wt,Z,Y=base(s,n,120,9)
        h=Z@rate@Y
        print(label,"cost",C,"score divided by cost",wt@score(h)@wr/C,flush=True)
