"""Population calculation for a variance intervention. No sample or fitted quantities enter."""
import math
import numpy as np
from scipy.special import ndtri,ndtr,roots_hermitenorm
from scipy.linalg import solve_sylvester
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
a=.125;w=.85;band=float(ndtri(.75))
def raw(x,b):
    t=np.exp(-.5*(w*x)**2)
    q=a*x+b*x**3;r=a+3*b*x*x
    return x+q*t,1+(r-w*w*x*q)*t,(6*b*x-2*w*w*x*r+w*w*((w*x)**2-1)*q)*t
def gauss(n):
    x,p=roots_hermitenorm(n)
    return x,p/math.sqrt(2*math.pi)
def shape():
    x,p=gauss(144)
    def slope(b):
        u,s,t=raw(x,b)
        return 2*p@(x*s*t)
    b=brentq(slope,-.51,-.36)
    v,dx,ddx=raw(x,b);c=1/math.sqrt(p@(dx*dx))
    D=lambda r:c*c*(p@(raw(r*x,b)[1]**2))
    return dict(b=b,a=a,w=w,c=c,slope=slope(b)*c**2,
            curvature=(D(1.0001)+D(.9999)-2*D(1))/1.e-8)
def phi(x):
    return np.exp(-.5*x*x)/math.sqrt(2*math.pi)
class Field:
    def __init__(self,dimension,spec,amplitude,n=144):
        self.d=dimension;self.a=amplitude
        self.x,self.p=gauss(n)
        self.b=spec['b'];self.c=spec['c']
    def components(self,r,m):
        P=self.x
        s=math.sqrt(max(1.-m*m,1e-14))
        lo=(-band-m*P)/s;hi=(band-m*P)/s
        prob=ndtr(hi)-ndtr(lo)
        mean=phi(lo)-phi(hi)
        square=prob+lo*phi(lo)-hi*phi(hi)
        V=1+self.a*(1-2*prob);U=-2*self.a*mean;W=1+self.a*(1-2*square)
        g,l,b=tuple(q*self.c for q in raw(r*P,self.b))
        A=np.array([g,l*P]);Ar=np.array([l*P,b*P*P])
        H=(A*self.p)@A.T
        Hr=(Ar*self.p)@A.T;Hr+=Hr.T.copy()
        h=self.p@(l*l);dh=2*self.p@(l*b*P)
        J=(A*(self.p*V))@A.T
        C=solve_sylvester(H,H,J)
        Ce=(self.p@(l*l*W))/(2*h)
        Cp=(self.p@(l*l*V))/(2*h)
        cross=np.linalg.solve(H+h*np.eye(2),A@(l*U*self.p))
        radial=-.5*(np.sum(Hr*C)+dh*(Ce+(self.d-2)*Cp))
        angular=-s/r**2*(H[0,1]*cross[0]+(H[1,1]-h)*cross[1])
        return np.array([radial,angular]),H,h
    def __call__(self,t,y):
        return self.components(*y)[0]
    def trace(self,m0,grid,levels):
        res=solve_ivp(self,[0,grid[-1]],[1,m0],rtol=4e-10,atol=1e-12,dense_output=True)
        assert res.success
        r,m=res.sol(grid)
        assert np.min(r)>.55 and np.max(r)<1.65 and np.max(abs(m))<.96
        rates=[]
        for level in levels:
            if m0**2>=level:rates.append(0.)
            elif m[-1]**2<level:rates.append(None)
            else:rates.append(brentq(lambda t:res.sol(t)[1]**2-level,0.,grid[-1]))
        return dict(path=np.vstack([r,m]).T.tolist(),times=rates)
    def rate(self):
        _,H,h=self.components(1.,0.)
        Q=4*self.a*band*phi(band)
        alpha=-Q*H[0,1]**2*h/np.linalg.det(H+h*np.eye(2))
        return float(alpha)
if __name__=='__main__':
    p=shape();print('shape',p)
    for d in (6,12,24):
        for m0 in [.15,.25]:
            for sig in [-.95,0,.95]:
                v=Field(d,p,sig)
                y=v.trace(m0,np.linspace(0,10,11),[.1,.2,.35,.5])
                print(d,m0,sig,round(v.rate(),4),'ends',np.round(np.array(y['path'])[[4,7,10],:],3).tolist(),y['times'])
