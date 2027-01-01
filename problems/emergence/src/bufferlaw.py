"""A priori response law for two complementary cycles. Integration uses no training samples."""
import math
import numpy as np
from scipy.special import ndtr,ndtri
from scipy.integrate import solve_ivp,quad
from affinelaw import coeff
from orderlaw import phi,codebook
p1=2*ndtr(-1.)
def policy_parameters(H,code):
    a=coeff(H,0.)
    factor=math.sqrt(2./math.pi)*phi/(4.*code['scale']**2)
    return dict(H=H,c=a['c'],A=a['a'],S=a['S'],factor=factor,g=factor*math.sqrt(2./math.pi))
def amplitude(m,p):
    return p['factor']*(1.-m*m)*(2.*ndtr(m/math.sqrt(1.-m*m))-1.)
def primitive(x,p):
    def rem(m):
        if m<.001:
            # expansion of erf(m/sqrt(2(1-m^2))) to relative order m^4
            return m*(2./3.+(4./9.+11./60.)*m*m)
        return p['g']/amplitude(m,p)-1./m
    q,err=quad(rem,0.,x,epsabs=1.e-11,epsrel=1.e-11)
    assert err<5.e-10
    return math.log(x)+q
def steps(d,alpha,exponent,p):
    b=max(8,2*round(alpha*d/(2*p['c']*math.log(d)**exponent)))
    return int(b),p['c']*b/d
def predicted(d,delta,p,m,levels):
    return [(primitive(math.sqrt(q),p)-primitive(abs(m),p))/(p['g']*delta**2) for q in levels]
def median(d,delta,p,levels):
    return [(primitive(math.sqrt(q),p)+.5*math.log(d)-math.log(ndtri(.75)))/(p['g']*delta**2) for q in levels]

def fields(m,spec):
    """Conditional first and second moments in a frozen response frame.

    v_j=E[D sign(P0) X | B=j] = N_j n0+T_j theta.
    """
    f=math.sqrt(2./math.pi)
    s=math.sqrt(max(1.e-16,1.-m*m))
    t1=2.*phi*(2.*ndtr(m/s)-1.)/spec['scale']
    n1=f*2.*ndtr(-1./s)/spec['scale']
    return ((-2.*phi/(1.-p1),(f/spec['scale']-n1)/(1.-p1),-t1/(1.-p1)),
            ( 2.*phi/p1,n1/p1,t1/p1))

def one(block,p,code,delta,initial,direction=1.,substeps=4):
    """Explicit deterministic group flows in the macroscopic scaling.
    State entries are a,h,q,x,t,log radius,m,n0 dot n,u dot n0.
    This is a finite-buffer approximation without empirical fitting.
    """
    a,h,q,x,t,lr,m=np.asarray(initial)[:7]
    Y=np.array([a,h,q,x,t,lr,m,1.,x])
    f=fields(m,code)
    C=p['c']
    def vel(y):
        a,h,q,x,t,lr,z,mn,mu=y;R=math.exp(2*lr)
        Nx=e*(N*mn+T*z)-a*(x+K*t*z)-R*q*(1.+K*z*z)
        U=e*(N*mu+T*t)-a*(h+K*t*t)-R*q*(x+K*t*z)
        Z=e*(N*m+T)-a*(1.+K)*t-R*q*z*(1.+K)
        P=e*(N+T*m)-a*(mu+K*t*m)-R*q*(mn+K*m*z)
        M=1.+(1.-a)**2+a*a*(h+K*t*t)+2.*a*R*q*(x+K*t*z)+R**2*q*q*(1.+K*z*z)
        M-=2.*e*(a*(N*mu+T*t)+R*q*(N*mn+T*z))
        L=q*Nx+C*q*q*M/2.
        return np.array([1.-a+U,2.*a*U+C*a*a*M,Nx-q*L,a*Nx+q*U+C*a*q*M-x*L,a*Z,L,q*Z-z*L,q*P-mn*L,a*P])
    for t0 in (1.,-1.):
        for bit,v in [(0,1.),(1,direction),(0,-1.),(1,-direction)]:
            K,N,T=f[bit];e=t0*v
            dt=delta*(p1 if bit else (1.-p1))/(4*substeps)
            for _ in range(substeps):
                k1=vel(Y);k2=vel(Y+.5*dt*k1);k3=vel(Y+.5*dt*k2);k4=vel(Y+dt*k3)
                Y+=dt/6.*(k1+2.*k2+2.*k3+k4)
    return Y[:7]
def design(d,p,code,rho,alpha,expo,levels,periods=300,substeps=1):
    B,delta=steps(d,alpha,expo,p)
    init=np.array([0.,rho**2,0.,0.,0.,math.log(rho),ndtri(.75)/math.sqrt(d)])
    tr=[init]
    for j in range(periods):
        tr.append(one(j,p,code,delta,tr[-1],substeps=substeps))
    z=np.array(tr)
    med=[]
    for level in levels:
        ok=z[:,6]**2>=level
        med.append(int(ok.argmax()) if ok.any() else None)
    return B,delta,dict(hits=med,path=z.tolist())
if __name__=='__main__':
    code=codebook();p=policy_parameters(.17,code)
    for d in (48,80,160,320):
        for alpha in (2.,4.,6.,9.):
            B,D,u=design(d,p,code,.5,alpha,1.,[.2,.35,.5],350,1)
            print(d,alpha,'B and delta',B,round(D,3),'ODE',u['hits'],'lead',np.round(median(d,D,p,[.2,.35,.5]),2),
                  'm2',round(u['path'][-1][6]**2,3),'logr',round(u['path'][-1][5],2),flush=True)
