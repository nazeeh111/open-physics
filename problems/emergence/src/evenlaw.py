"""Order gain and clock in an even rank-four normalized neuron."""
import math
import numpy as np
from scipy.special import roots_hermitenorm,roots_legendre,ndtr,ndtri
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq,minimize_scalar
from scipy.integrate import quad
from numpy.polynomial import Polynomial
def formula(a=.25):
    P=Polynomial([.375,-.75*(1.+a),.125*(1.+a)**2])
    z,w=roots_hermitenorm(128);w/=math.sqrt(2*math.pi)
    P=P/math.sqrt(w@((P(z*z)**2)*np.exp(-a*z*z)))
    return dict(a=a,p=P.coef.tolist())
def pair(x,f):
    u=x*x;A,B,C=f['p'];g=A+u*(B+C*u)
    fac=np.exp(-.5*f['a']*u)
    return g*fac,x*(2*B+4*C*u-f['a']*g)*fac
def density(x):
    return np.exp(-x*x/2.)/math.sqrt(2*math.pi)
def constants(f):
    z,w=roots_hermitenorm(164);w/=math.sqrt(2*math.pi)
    q,q1=pair(z,f)
    assert abs(w@q)<4.e-12 and abs(w@((z*z-1)*q))<4.e-12 and abs(w@(q*q)-1.)<2.e-12
    assert abs(w@((z**4-6*z*z+3)*q))>.05
    return dict(Q=float(w@((z*z-1)*q*q)),C=[float(w@(q**k*q1*q1)) for k in range(3)])
class Inverse:
    """The root set of the polynomial times Gaussian, split at all critical values."""
    def __init__(self,f):
        self.f=f;P=Polynomial(f['p'])
        self.x=np.r_[0.,np.sqrt((2*P.deriv()-f['a']*P).roots()),26.]
        self.values=pair(self.x,f)[0]
        self.v=np.sort(np.r_[self.values[:-1],0.])
        self.s=constants(f)
    def roots(self,y):
        out=[]
        for lo,hi,g,h in zip(self.x,self.x[1:],self.values,self.values[1:]):
            if y>min(g,h) and y<max(g,h):
                out.append(brentq(lambda x:pair(x,self.f)[0]-y,lo,hi,xtol=1.e-13))
        return np.array(out)
    def rate(self,y,c):
        r=self.roots(y)
        if not len(r):return None
        p=density(r)/np.abs(pair(r,self.f)[1]);D=self.s['C']
        q=p@(r*r-1)/sum(p)
        return -.5*self.s['Q']*q-.5*c*(D[0]*y*y-2.*D[1]*y+D[2])
    def bands(self,c,N=400):
        ret=[]
        for lo,hi in zip(self.v,self.v[1:]):
            grid=lo+(hi-lo)*(.5+.5*np.cos(np.linspace(math.pi,0.,N+1))*(1-1.e-9))
            rates=np.array([self.rate(q,c) for q in grid])
            if np.any(~np.isfinite(rates)):raise ValueError('no inverse')
            mid=[brentq(lambda z:self.rate(z,c),grid[i],grid[i+1]) for i in np.flatnonzero(rates[:-1]*rates[1:]<0.)]
            for a,b in zip([lo,*mid],[*mid,hi]):
                if self.rate(.5*(a+b),c)>0:
                    if ret and abs(ret[-1][-1]-a)<1.e-12:ret[-1][1]=float(b)
                    else:ret.append([float(a),float(b)])
        return ret
def splits(f,intervals):
    inv=Inverse(f)
    x=[0.,*list(np.arange(1.,14.,1.))]
    x.extend(inv.x[1:-1])
    for a,b in intervals:
        for q in [a,b]:
            if abs(q)>1.e-13:x.extend(t for t in inv.roots(q) if t<13.)
            else:x.extend(np.sqrt(Polynomial(f['p']).roots()))
    return sorted(set(x))
def region(y,intervals):
    return np.logical_or.reduce([((y>=lo)&(y<=hi)) for lo,hi in intervals])
def quadrature(f,bands,nz=18):
    e=splits(f,bands)
    u,p=roots_legendre(nz)
    x=[];q=[]
    for a,b in zip(e,e[1:]):
        if b-a<1.e-13:continue
        z=(a+b)/2.+(b-a)*u/2.
        x.append(z);q.append(p*(b-a)*density(z))
    z=np.concatenate(x);w=np.concatenate(q)
    y=pair(z,f)[0];above=region(y,bands)
    assert abs(w.sum()-1)<1.e-10 and 0<w@above<1
    return z,w,above
def summarize(f,bands,c,nz=18):
    z,w,s=quadrature(f,bands,nz);y=pair(z,f)[0]
    d=constants(f);P,B,C=d['C'];E=.5*(P*y*y-2*B*y+C)
    def one(mask):
        h=w*mask;p=h.sum();h=h/p
        b=-.5*d['Q']*(h@(z*z-1.))
        r=h@E;v=h@(z*z*2.*E)
        return dict(p=float(p),slope=float(b),D=float(r),V=float(v),A=float(b-c*r),gain=float(p*c*(b-c*r)))
    return [one(mask) for mask in [s,~s,np.ones_like(s)]]
def flow(f,bands,c,nz=18,nu=72,nm=181):
    z,w,s=quadrature(f,bands,nz)
    q=(w*s);q/=q.sum();z=z[:,None];y=pair(z,f)[0]
    u,p=roots_hermitenorm(nu);p/=math.sqrt(2.*math.pi)
    grid=np.linspace(0.,1.,nm);b=[];kernel=[]
    for m in grid:
        x=m*z+math.sqrt(1.-m*m)*u
        g,gp=pair(x,f)
        v=(y-g)*gp
        b.append(float(q@(v*(z-m*x)-.5*m*c*v*v)@p))
        kernel.append(float(w@(y*g)@p))
    np.testing.assert_allclose(b[0],0.,atol=1.e-12)
    np.testing.assert_allclose(kernel[-1],1.,atol=1.e-10)
    b[0]=0.;b[-1]=0.;kernel[0]=0.;kernel[-1]=1.
    return grid,np.array(b),np.array(kernel)
def prediction(f,bands,c,levels,nz=18,nu=72,nm=181):
    pos,neg,base=summarize(f,bands,c,nz)
    A=pos['A']
    x,b,K=flow(f,bands,c,nz,nu,nm)
    k=CubicSpline(x,K);d=CubicSpline(x,b,bc_type=((1,A),'not-a-knot'))
    assert A>0 and neg['A']<0
    sigma=math.sqrt(c*neg['V']/(-2.*neg['A'])+c*pos['V']/(2.*A))
    forecasts=[]
    for t in levels:
        z=brentq(lambda r:2.-2.*k(r)-t,0.,1.)
        if d(np.linspace(.0001,z,801)).min()<=0.:
            forecasts.append(None);continue
        s,err=quad(lambda u:A/d(u)-1./u,0,z,epsabs=2.e-9,epsrel=2.e-9,limit=180)
        assert err<2.e-5
        j=float(math.log(z)+s)
        forecasts.append(dict(x=float(z),integral=j,sd=sigma,risk=t))
    return dict(gain=pos['gain'],groups=[pos,neg,base],b=b.tolist(),kernel=K.tolist(),x=x.tolist(),levels=forecasts)
if __name__=='__main__':
    f=formula();print(f,constants(f),flush=True)
    inv=Inverse(f)
    print('critical',inv.x,inv.values,flush=True)
    for c in [.025,.035,.045,.055,.065,.08,.11]:
        bands=inv.bands(c,80)
        a=summarize(f,bands,c)
        print(c,'bands',bands,'moments',np.round(list(a[0].values()),6),'neg',round(a[1]['A'],4),flush=True)
        x,y,k=flow(f,bands,c,12,44,81)
        print('angle',np.round(y[[8,24,40,56,64,72,76,79]],4),'risk m=.99',2.-2.*k[-2],flush=True)

def exact_kernel(f,m):
    m=np.asarray(m);a=f['a'];p=f['p']
    den=(1.+a)**2-a*a*m*m
    w=(1.+a-a*m*m)/den;v=m/den
    def mon(j,k):
        if j<0 or k<0 or (j+k)%2:return 0.
        if j+k==0:return np.ones_like(m)
        if j==0:return (k-1)*w*mon(0,k-2)
        return (j-1)*w*mon(j-2,k)+k*v*mon(j-1,k-1)
    return np.sum([p[j]*p[k]*mon(2*j,2*k) for j in range(3) for k in range(3)],axis=0)/np.sqrt(den)
def trigger(f,level):
    return brentq(lambda x:2.-2.*float(exact_kernel(f,x))-level,0.,1.,xtol=2.e-14)
def price(f,c,intervals):
    return summarize(f,intervals,c,24)[0]['gain']
def optimal(f):
    inv=Inverse(f)
    def value(c):return price(f,c,inv.bands(c,60))
    z=minimize_scalar(lambda u:-value(u),bounds=(.05,.095),method='bounded',options={'xatol':1.e-8})
    return float(z.x),float(-z.fun)
