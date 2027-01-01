"""A rotating pair of sectors. All forecasts use exact angular moments."""
import math
import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr,ndtri

def label_spec():
    span=.35;n=64
    scale=math.sqrt(1.+span*span*(n+1)/(3.*(n-1)))
    return dict(span=span,count=n,scale=scale)
def alphabet():
    a=label_spec()
    return (1.+a['span']*np.linspace(-1.,1.,a['count']))/a['scale']
def decode(i):
    return ((i%4)+((i//4)%4)+i//16)%4
def constants(c=.19):
    lab=label_spec()
    h=1./(2.*lab['scale'])
    g=h-1.25*c
    sigma=math.sqrt(1.+1.25*c/g)
    z2=( -(1.-1.5*c)+math.sqrt((1.-1.5*c)**2+4.*c*g/h))/(2.*c)
    return dict(c=c,channel=lab,lam=h,g=g,w=h+1.25*c,efficiency=c*g,sd=sigma,saturation=z2,
           optimal=math.asin(1./math.sqrt(3.)))
def reflection(t):
    return np.array([[math.cos(2*t),math.sin(2*t)],[math.sin(2*t),-math.cos(2*t)]])
def field(m,t,p):
    h=p['lam'];c=p['c'];y=reflection(t)@m
    return h*y-(1.25*c+h*(1.+c*(m@m-1.5))*(m@y))*m
def axial(z,p):
    c=p['c']
    return z*(p['g']-p['lam']*z*z*(1.-1.5*c+c*z*z))
def primitive(t,p):
    z=math.sqrt(t)
    if t<=0. or t>=p['saturation']:raise ValueError(t)
    def f(x):
        return p['lam']*x*(1.-1.5*p['c']+p['c']*x*x)/(p['g']-p['lam']*x*x*(1.-1.5*p['c']+p['c']*x*x))
    q,err=quad(f,0.,z,epsabs=1.e-13,epsrel=1.e-13)
    assert err<1.e-9
    return math.log(z)+q
def gain(beta):
    return math.cos(beta)**2*abs(math.sin(beta))
def predict(d,N,beta,t,p):
    x=np.arange(1,N//d+1)
    r=primitive(t,p);P=gain(beta)
    if P==0.:return dict(level=t,clock=None,prob=0.,trajectory=x.__mul__(0.).tolist(),zero=0.)
    centre=.5*math.log(d)+r-math.log(P*p['sd'])
    tail=2.*ndtr(-np.exp(centre-p['efficiency']*x))
    null=2.*ndtr(-np.exp(centre+math.log(P)-p['efficiency']*x))
    return dict(level=t,J=r,P=P,clock=(centre-math.log(ndtri(.75)))/p['efficiency'],
                prob=float(tail[-1]),trajectory=tail.tolist(),zero=float(null[-1]))
def size(d,p,t,prob):
    q=.5*math.log(d)+primitive(t,p)-math.log(gain(p['optimal'])*p['sd']*ndtri(1.-prob/2.))
    return int(math.ceil(q/p['efficiency']))*d
if __name__=='__main__':
    p=constants();print(p)
    for d in (128,256,1024,4096,16384,32768):
        N=size(d,p,.25,.75)
        print(d,N,'N/d',N//d,[(round(predict(d,N,b,.25,p)['prob'],3),round(predict(d,N,b,.25,p)['clock'],2))
                    for b in (p['optimal'],d**(-.25))])
