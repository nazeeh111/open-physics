"""Flow and recursive response for a common sample split and factorized linear predictor."""
import math
import numpy as np
from scipy.special import ndtr
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

def words(n):
    x='A';y='B'
    for _ in range(n):x,y=x+y,y+x
    return x,y
def teacher(p=1./3.):
    b=lambda a:-math.log(math.exp(-a)-p)
    a=brentq(lambda x:x*math.exp(-x)-b(x)*math.exp(-b(x)),0.,-math.log(p)-1.e-8,xtol=1.e-14)
    return dict(p=p,a=a,b=b(a))
def conditional(f):
    a,b,p=f['a'],f['b'],f['p']
    l,r=math.sqrt(2*a),math.sqrt(2*b)
    prob=2.*(ndtr(r)-ndtr(l));n=math.sqrt(2/math.pi)
    d=prob+n*(l*math.exp(-a)-r*math.exp(-b))
    sd=math.sqrt(p*p+prob*(1.-2*p))
    f.update(sd=sd)
    k=n*p*(1.-p)/sd
    return np.array([[prob,k,d,prob*(1.-p)**2/sd**2],[1.-prob,-k,1.-d,(1.-prob)*p*p/sd**2]])
def target(z,f):
    t=z*z/2.
    return np.sign(z)*(((t>=f['a'])&(t<=f['b']))-f['p'])/f['sd']
def coeff(a,h,c,eps=1.):
    # D_F applied to B=h-a^2 by the mean field of the whole population at s=0.
    A=a*a;S=eps+A*h;dB=c*A*S
    d2B=c*(-2.*A*h*S+A*(-2.*A*h*h-2.*A*A*h+c*A*A*S))
    B=h-A
    return np.array([B,(B*B-dB)/8.,(B**3-3.*B*dB+d2B)/128.])
def elementary(vals,y,c):
    p,C,D,I=vals
    s,a,h=y
    return np.array([a*C-a*a*D*s,
            C*s-a*(D*s*s+p*h),
            -2.*p*a*a*h+c*a*a*(I-2*a*s*C+a*a*(D*s*s+p*h))])
def predict(M,c,rho,T,n,sub=8):
    # Entries of M include their own group probability so each letter
    # contributes T/2^(n-1) times the marked vector field.
    out=[]
    h=T/(2**(n-1)*sub)
    for word in words(n):
        y=np.array([0.,1./rho,rho*rho])
        for letter in word:
            u=M[int(letter=='B')]
            for _ in range(sub):
                k1=elementary(u,y,c)
                k2=elementary(u,y+.5*h*k1,c)
                k3=elementary(u,y+.5*h*k2,c)
                k4=elementary(u,y+h*k3,c)
                y+=h*(k1+2.*k2+2.*k3+k4)/6.
        out.append(y)
    out=np.array(out)
    return out,(out[0,0]*out[0,1]-out[1,0]*out[1,1])
def asymptote(M,c,rho,t):
    a=1./rho
    return M[0,1]*a*a*coeff(a,rho*rho,c)*t**np.arange(2,5)
if __name__=='__main__':
    M=conditional(teacher())
    print(M)
    for c in (.1,.2,.4):
        for T in (.5,.8,1.2):
            for rho in (.65,.8,1.,1.25,1.6):
                ex=np.array([predict(M,c,rho,T,n,16)[1] for n in (1,2,3)])
                print(c,T,rho,np.round(ex,6),np.round(asymptote(M,c,rho,T),6),flush=True)
