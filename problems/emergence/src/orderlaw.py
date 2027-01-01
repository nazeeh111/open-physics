"""Order-controlled transfer in an affine predictor with conditional moment matching."""
import math
import numpy as np
from scipy.integrate import quad,solve_ivp
from scipy.special import ndtr,ndtri,erf
from scipy.optimize import brentq
from affinelaw import coeff
from affinefilter import projected

def codebook(depth=6,span=.25):
    n=1<<depth
    scale=math.sqrt(1.+span**2*(n+1)/(3.*(n-1)))
    return dict(count=n,scale=scale,span=span)
def values(code):
    n=code['count']
    return (1.+code['span']*(2.*np.arange(n)/(n-1)-1.))/code['scale']
phi=math.exp(-.5)/math.sqrt(2.*math.pi)
def constant(H,rho,code):
    z=coeff(H,0)
    z['noise']=projected(H,0,0.)
    factor=math.sqrt(2./math.pi)*phi/code['scale']**2
    gain=factor*math.sqrt(2./math.pi)
    a=z['a'];S=z['S']
    g=z['g']+gain
    assert g>0.
    def ode(t,y):
        r,l,v=y
        s=coeff(H,0,r)
        return [-S*r*(1.-H/(r+a*a)),s['g']-z['g'],
                math.exp(-2.*(g*t+l))*projected(H,0,r)]
    t=260.
    s=solve_ivp(ode,(0.,t),[rho**2,0.,0.],method='DOP853',rtol=3.e-12,atol=1.e-14)
    assert s.success
    r,l,v=s.y[:,-1]
    v+=math.exp(-2*(g*t+l))*projected(H,0,0.)/(2*g)
    p=dict(H=H,rho=rho,**z,gain=gain,factor=factor,growth=g,C=float(math.exp(l)),added=float(v))
    p['limit']=float(brentq(lambda m:drift(m,p),1.e-6,.999999)**2)
    return p
def drift(m,p):
    return p['g']*m+p['factor']*(1-m*m)*erf(m/math.sqrt(2.*(1.-m*m)))
def primitive(z,p):
    g=p['growth']
    assert 0.<z*z<p['limit']
    def remainder(x):
        if x<1.e-6:return 2.*p['gain']*x/(3.*g)
        return g/drift(x,p)-1./x
    a,err=quad(remainder,0.,z,epsabs=3.e-12,epsrel=3.e-12)
    assert err<1.e-9
    return math.log(z)+a
def forecasts(d,p,m0,grid,levels):
    q=np.sqrt(d)*m0
    c=p['c'];g=p['growth'];V=p['added']
    out=[]
    for level in levels:
        k=primitive(math.sqrt(level),p)
        prefix=.5*math.log(d)+k-math.log(p['C'])
        a=np.exp(prefix-g*c*c*grid)
        prior=2.*ndtr(-a/math.sqrt(1.+V))
        m=q[:,None]
        cond=ndtr((m-a)/math.sqrt(V))+ndtr((-a-m)/math.sqrt(V))
        cond[m0*m0>=level]=1.
        med=(prefix-math.log(ndtri(.75)*math.sqrt(1.+V)))/(g*c*c)
        out.append(dict(level=level,prior=prior.tolist(),conditional=cond.tolist(),median=med,primitive=k))
    return out
def warning(d,p,block,level):
    span=int(math.ceil(48./math.sqrt(d)))
    cutoff=1./math.sqrt(d)
    lead=(primitive(math.sqrt(level),p)-primitive(math.sqrt(cutoff),p))/(p['growth']*p['c']**2)
    gain=2.*p['growth']*p['c']**2*span
    adj=gain/(-math.expm1(-gain))
    return dict(span=span,cutoff=cutoff,lead=lead,adj=adj,
           threshold=level,expected_lead_samples=lead*d*d,checks=block)
def alarm(d,p,spec,stats):
    # stats has only sums of observable functions of the two labels and responses
    # before either update, accumulated over d*d examples in each column.
    z=np.pad(np.cumsum(stats,axis=1),((0,0),(1,0)))
    n=spec['span']
    estimate=spec['adj']*(z[:,n:]-z[:,:-n])/(2*phi*d*d*n)
    hit=estimate>=spec['cutoff']
    seen=np.any(hit,axis=1)
    ix=hit.argmax(axis=1)
    issued=np.where(seen,ix+n,np.inf)
    measured=estimate[np.arange(len(ix)),ix]
    # Use only the locked level for the lead, to avoid an arbitrary high score at the stop.
    return issued,issued+spec['lead'],np.where(seen,measured,0.)
if __name__=='__main__':
    p=constant(.17,.5,codebook())
    print(p)
    for d in (48,80,128):
        print(d,[(round(f['median'],2),round(f['prior'][-1],3)) for f in forecasts(d,p,np.array([.05]),np.arange(1,441),[.2,.35,.5])],
              warning(d,p,440,.35))
