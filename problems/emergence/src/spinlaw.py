"""A transfer test in a mean-field magnet. No interacting spin trajectory is used for design."""
import math
import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr,ndtri
from functools import lru_cache

def langevin(x):
    if abs(x)<.05:return x*(1/3+x*x*(-1/45+x*x*(2/945+x*x*(-1/4725+x*x*2/93555))))
    return 1/math.tanh(x)-1/x

def field(z):return langevin(6*z)-z

@lru_cache(None)
def coordinate(z):
    if not 0<z<.79:raise ValueError(z)
    def f(x):
        if abs(x)<1.e-5:return 4.8*x
        return (2*x-langevin(6*x))/(field(x)*x)
    v,err=quad(f,0.,z,epsrel=1.e-12,epsabs=1.e-12)
    assert err<1.e-10
    return z*math.exp(v)

def budget(n,z=.35,prob=.75):
    x=math.log(coordinate(z)*9*math.sqrt(n*1.5)/ndtri(1.-prob/2.))
    return 8*round(n*x/8)

def define(n,T):
    # Four duration quotas are exactly equal. Letter 3 represents the oblique axis.
    q=T//4;r=T//8;l=n//8
    assert n%8==T%8==0 and q>l and q%2==0
    long=[[0,q],[3,r],[1,q],[3,r],[2,q]]
    straight=[[0,q],[3,q],[1,q],[2,q]]
    short=[[0,q],[3,q-l],[1,q],[3,l],[2,q]]
    scores=[('split',long,1/math.sqrt(3)),('single',straight,1/math.sqrt(3)),
            ('no bridge to z',long,0.),('short second pulse',short,1/math.sqrt(3)),
            ('weak bridge',long,n**(-.125)),('one block per axis, weak',straight,n**(-.125))]
    out=[]
    for name,b,delta in scores:
        axes=np.vstack([np.eye(3),np.array([math.sqrt((1-delta**2)/2)]*2+[delta])])
        assert all(sum(t for a,t in b if a==j)==q for j in range(4))
        out.append(dict(name=name,blocks=b,axes=axes.tolist()))
    return out

def gram_transfer(seq):
    return float(np.prod([abs(a@b) for a,b in zip(seq,seq[1:])]))

def tails(arm,n,T,z):
    seq=[np.asarray(arm['axes'][j]) for j,_ in arm['blocks']]
    geom=gram_transfer(seq)
    pulse=(1-math.exp(-.25)) if arm['name']=='short second pulse' else 1.
    frac=geom*pulse
    factor=math.sqrt(1.5*n)*coordinate(z)
    x=np.linspace(0.,T/n,65)[1:]
    def curve(p):
        return 2.*ndtr(-factor*np.exp(-x)/p) if p>0. else np.zeros_like(x)
    return dict(product=geom,finite_pulse=frac,leading=curve(frac).tolist(),
          median=math.log(factor/(frac*ndtri(.75))) if frac else None,
          omit=curve(1.).tolist(),long=curve(geom).tolist())

def linear(arm,n,T,levels,key,count):
    # Integrate the normal law of all preceding endpoints. At the current time
    # integrate out the complete innovation in the direction being tested.
    rng=np.random.default_rng(key)
    x=rng.standard_normal((count,3))/math.sqrt(3)
    miss=np.ones((len(levels),count),bool)
    h=np.array([coordinate(z)*math.sqrt(n) for z in levels])
    grid=[round(k*T/64) for k in range(1,65)]
    out=[];C=np.eye(3)/3;unstopped=[]
    i=0;start=0
    for j,b in arm['blocks']:
        v=np.array(arm['axes'][j]);P=np.outer(v,v);Q=np.eye(3)-P
        proj=x@v
        while i<len(grid) and grid[i]<=start+b:
            dt=(grid[i]-start)/n;w=math.exp(-dt);sd=math.sqrt((1-w*w)/3)
            u=h[:,None]*w
            tail=ndtr((proj-u)/sd)+ndtr((-proj-u)/sd)
            out.append(1.-np.mean(miss*(1.-tail),axis=1))
            i+=1
        dt=b/n
        w=math.exp(-dt)
        dec=math.sqrt((1-w*w)/3)
        noise=rng.standard_normal((count,3))
        x=((x+dec*noise)@P)/w+(w*x+dec*noise)@Q
        miss&=np.abs(x@v)<h[:,None]
        A=P/w+Q*w
        C=A@C@A+dec**2*(P/w**2+Q)
        unstopped.append(2.*ndtr(-h/math.sqrt(v@C@v)))
        start+=b
    assert i==64 and start==T
    return np.array(out).T,np.array(unstopped).T

def forecast(arm,n,T,levels,key,count=16384):
    z=levels[1];lead=tails(arm,n,T,z)
    a,H=linear(arm,n,T,levels,[key,0],count)
    b,_=linear(arm,n,T,levels,[key,1],count)
    est=(a+b)*.5
    lead.update(linear=est.tolist(),difference=float(np.max(abs(a-b))),endpoints=H.tolist())
    return lead

if __name__=='__main__':
    for n in [256,2048,16384,65536]:
        T=budget(n)
        print(n,T/n,[(b['name'],round(tails(b,n,T,.35)['leading'][-1],3)) for b in define(n,T)])
