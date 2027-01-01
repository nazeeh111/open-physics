"""Pilot information, transfer probabilities and acquisition clocks. All inputs are public laws."""
import math
from functools import lru_cache
import numpy as np
from scipy.integrate import quad,cumulative_simpson,solve_ivp
from scipy.special import eval_hermitenorm,ndtr,ndtri,roots_hermitenorm
from scipy.optimize import brentq
from scipy.interpolate import PchipInterpolator
from wordlaw import teacher

def specification(k):
    if k==2:
        a=ndtri(.75);cuts=[-a,a]
    elif k==3:
        a=math.sqrt(2*math.log(2));cuts=[-a,0.,a]
    elif k==5:
        p=teacher(.5)
        a,b=[math.sqrt(2*p[l]) for l in ('a','b')];cuts=[-b,-a,0.,a,b]
    else:raise ValueError(k)
    u=np.array(cuts);jumps=2*(-1.)**np.arange(k-1,-1,-1);start=(-1)**k
    # Integrating h_l by parts as a signed sum at the jumps.
    def coeff(l):
        if l==0:return start+float(jumps@ndtr(-u))
        return float((jumps*np.exp(-.5*u*u))@eval_hermitenorm(l-1,u)/math.sqrt(2.*math.pi*math.factorial(l)))
    assert all(abs(coeff(i))<2.e-12 for i in range(k)) and coeff(k)>.02
    return dict(k=k,cuts=u.tolist(),start=start,jumps=jumps.tolist(),leading=coeff(k))
def response(x,f):
    return 1.-2.*((f['k']-np.searchsorted(f['cuts'],x,side='right'))%2)
def regression(z,R,f):
    # z is a projection on a unit direction, R a squared projection length.
    x=np.sqrt(R)*np.asarray(z);sd=np.sqrt(1.-np.asarray(R))
    out=np.full(x.shape,float(f['start']))
    for a,j in zip(f['cuts'],f['jumps']):out+=float(j)*ndtr((x-a)/sd)
    return np.clip(out,-1.,1.)

def derivative(phi,f):
    # d/dphi of K(sin phi), valid away from both endpoints.
    u=np.asarray(phi);m=np.sin(u);q=np.cos(u)**2
    out=np.zeros_like(u)
    for a,i in zip(f['cuts'],f['jumps']):
        for b,j in zip(f['cuts'],f['jumps']):
            # Separate the common jump singularity to avoid cancellation at m=1.
            if a==b:t=a*a/(1.+m)
            elif a==-b:t=a*a/(1.-m)
            else:t=(a*a-2.*m*a*b+b*b)/(2*q)
            out+=i*j/(2*math.pi)*np.exp(-t)
    return out
def kernel(m,f):
    if m==1.:return 1.
    if m==-1.:return float(f['start'])
    return quad(lambda x:float(derivative(x,f)),0.,math.asin(m),epsabs=2.e-13,epsrel=1.e-12)[0]
@lru_cache(None)
def kernel_grid(k):
    f=specification(k)
    p=np.linspace(0.,math.pi*.5,8193)
    y=derivative(p[:-1],f)
    last=sum(j*j*math.exp(-a*a/2)/(2*math.pi) for a,j in zip(f['cuts'],f['jumps']))
    z=cumulative_simpson(np.r_[y,last],x=p,initial=0.)
    assert abs(z[-1]-1.)<1.e-11
    return PchipInterpolator(p,z)
def curve(m,k):
    a=np.clip(m,-1.,1.)
    val=kernel_grid(k)(np.arcsin(abs(a)))
    return (np.sign(a)**k)*val
def level(f,lam,acc):
    return brentq(lambda m:.5+.5*lam*kernel(m,f)-acc,.01,.99999999,xtol=1.e-13)
def strength(d,N,k,lam):
    f=specification(k)
    return (lam*f['leading'])**2*N*(N/d)**k*(k/(k+1))**k/(k+1)
def budget(d,k,lam,prob):
    return (4*ndtri(prob)**2/strength(d,1,k,lam))**(1/(k+1))
def info(sizes,b,d,f,lam):
    leading=(lam*f['leading'])**2*b*sum((a/d)**f['k'] for a in sizes)
    finite=lam**2*b*sum(kernel(a/d,f) for a in sizes)
    return dict(I=leading,asymptotic=float(ndtr(math.sqrt(leading)/2.)),
          correction=finite,approx=float(ndtr(math.sqrt(max(finite,0.))/2.)))

def linear(t,c=1.):
    s=-np.expm1(-c*t)
    q=np.exp(-c*(2.-c)*t)*(-np.expm1(-c*c*t))
    return s/np.sqrt(np.maximum(s*s+q,1.e-30))
def nonlin_field(c,Q=56,L=401):
    # Gaussian quadrature in the row coordinate and the orthogonal coordinate.
    x,w=roots_hermitenorm(Q);w=w/math.sqrt(2*math.pi)
    p=x[None,:];u=x[:,None];g=np.tanh(p);b=1-g*g
    grid=np.linspace(0.,1.,L);vals=[]
    for m in grid:
        v=np.tanh(m*p+math.sqrt(max(0.,1.-m*m))*u)
        gain=(1.-m*m)*(w@(b*(1.-v*v))@w)
        correction=m*.5*(w@((v-g)**2*b**2)@w)
        vals.append(c*(gain-c*correction))
    assert min(vals[:-1])>0
    return PchipInterpolator(grid,vals)
@lru_cache(None)
def clocks(k,lam,levels,T,c0,c1):
    f=specification(k)
    m=[level(f,lam,a) for a in levels]
    times=np.linspace(0.,T,201)
    stop0=[brentq(lambda t:linear(t,c0)-z,1.e-10,500.) for z in m]
    gains=[];passages=[]
    for Q,L in [(60,601),(96,1001)]:
        b=nonlin_field(c1,Q,L)
        sol=solve_ivp(lambda t,u:b(np.clip(u,0.,1.)),[0.,max(300.,T)],[0.],
              method='DOP853',rtol=5.e-11,atol=1.e-12,dense_output=True)
        assert sol.success
        gains.append(sol.sol(times)[0])
        passages.append([brentq(lambda t:sol.sol(t)[0]-z,0.,max(300.,T)) for z in m])
    return dict(levels=m,times=times.tolist(),medians=[stop0,passages[-1]],
            sensitivity=float(np.max(abs(np.asarray(passages[0])/passages[1]-1))),
            cosine=[linear(times,c0).tolist(),gains[-1].tolist()])
if __name__=='__main__':
    for k in (2,3,5):
        f=specification(k)
        print('degree, coefficient',k,f['leading'],'cuts',f['cuts'],flush=True)
        for d in [96,192,320,4096,65536,1048576]:
            N=round(budget(d,k,.9,.68));a=round(N*k/(k+1))
            print(d,N,a,round(a/d,3),'before',None if a>=d else round(.5+.45*kernel(math.sqrt(a/d),f),4),
                  'finite',None if a>=d else round(info([a],N-a,d,f,.9)['approx'],4),flush=True)
        v=clocks(k,.9,(.62,.70,.78),25.,1.,.65);print(v['medians'],v['sensitivity'],flush=True)
