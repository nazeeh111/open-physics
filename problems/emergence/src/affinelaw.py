"""Affine two-unit network. Scalar fluctuation theory and an analytic family of teachers."""
import math
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import ndtr,ndtri
from scipy.optimize import brentq

def gaussian_moments(a,w,n=26):
    """Moments E[Z^j exp(-a Z^2) exp(iwZ)] of a standard normal."""
    h=1.+2*a
    vals=[math.exp(-w*w/(2*h))/math.sqrt(h)]
    for j in range(n):
        vals.append((1j*w*vals[j]+(j*vals[j-1] if j else 0))/h)
    return np.asarray(vals)

def signal(a,w,rank,outer=False):
    """An odd smooth high-pass link. Subtract every nonzero degree below rank."""
    assert rank%2==1 and 5<=rank<=11
    n=rank+2
    G=gaussian_moments(0.,0.,2*n+6).real
    phi=gaussian_moments(a,w,2*n+6)
    f=phi[1:].real if outer else phi.imag
    q=(gaussian_moments(2*a,0.,2*n+6).real+
          (1. if outer else -1.)*gaussian_moments(2*a,2*w,2*n+6).real)*.5
    if outer:q=q[2:]
    H=[np.array([1.]),np.array([0.,1.])]
    for j in range(1,rank):
        H.append(np.r_[0.,H[j]]-j*np.r_[H[j-1],0.,0.])
    b=np.zeros(rank)
    for j in range(1,rank,2):b[:j+1]+=H[j]*(H[j]@f[:j+1])/math.factorial(j)
    b2=np.convolve(b,b)
    def integral(p,x,i=0):return p@x[i:i+len(p)]
    def square(i):return q[i]-2*integral(b,f,i)+integral(b2,G,i)
    sd=float(np.sqrt(square(0)))
    coeff=(integral(H[rank],f)-integral(np.convolve(H[rank],b),G))/(sd*math.sqrt(math.factorial(rank)))
    assert abs(coeff)>1.e-16
    return dict(a=a,w=w,rank=rank,outer=bool(outer),polynomial=b[1::2].tolist(),sd=sd,
          Q=float(square(2)/sd**2-1.),leading=float(coeff))
def target(z,t):
    r=z*z;pol=np.polynomial.polynomial.polyval(r,t['polynomial'])
    raw=(z*np.cos(t['w']*z) if t['outer'] else np.sin(t['w']*z))*np.exp(-t['a']*r)
    return 1.+(raw-z*pol)/t['sd']

def coeff(H,Q,R=0.):
    a=1./(1.+H);S=1.+a*H;c=2.*H/S
    D=R+2.*a*a+H
    K=.5*H*(R+a*a+H)/(R+a*a)
    g=(-a*a*Q-K*S)/D
    b=-Q*(a*a-K)/D
    noise=c*S*(S+Q)/(2.*(R+a*a))
    return dict(a=a,c=c,S=S,g=g,b=b,noise=noise)
def transient(H,Q,rho):
    f=coeff(H,Q)
    a=f['a'];S=f['S'];g=f['g'];b=f['b']
    assert H<a*a and Q>-1.
    def ode(t,y):
        R,L,V=y
        z=coeff(H,Q,R)
        return [-S*R*(1.-H/(R+a*a)),z['g']-g,
                z['noise']*math.exp(-2.*(L+g*t)) if g>0 else 0.]
    s=solve_ivp(ode,(0.,220.),[rho**2,0.,0.],method='DOP853',rtol=2.e-12,atol=5.e-15)
    if not s.success:raise ValueError(s.message)
    R,L,V=s.y[:,-1]
    if g>0:
        V+=f['noise']*math.exp(-2.*(L+220.*g))/(2.*g)
    return dict(H=H,Q=Q,rho=rho,**f,C=float(math.exp(L)),
                added=float(V),fixed=float(g/b) if g>0 else 0.,Remainder=float(R))
def clock(arm,d,levels,grid,m0):
    """CDF on number of updates divided by d^2. m0 is known before the first example."""
    t=np.asarray(grid);q=np.asarray(m0)*math.sqrt(d)
    g=arm['g'];b=arm['b'];c=arm['c']
    ans=[]
    for l in levels:
        if g>0 and l<arm['fixed']:
            pref=math.sqrt(d*l/(1.-l*b/g))/arm['C']
            cutoff=pref*np.exp(-g*c*c*t)
            sd=math.sqrt(arm['added'])
            z=cutoff[None,:]
            cond=ndtr((q[:,None]-z)/sd)+ndtr((-q[:,None]-z)/sd)
            pop=2.*ndtr(-cutoff/math.sqrt(1.+sd*sd))
            med=math.log(pref/(ndtri(.75)*math.sqrt(1.+sd*sd)))/(g*c*c)
        else:
            cond=np.zeros((len(q),len(t)));pop=np.zeros_like(t);med=None
        ans.append(dict(level=l,pop=pop.tolist(),conditional=cond.tolist(),median=med))
    return ans
def joint(table,d,levels,grid,m0):
    """Forecast all time points and thresholds using the same effective seed per replicate."""
    curves=clock(table,d,levels,grid,m0)
    for v in curves:
        hit=(np.asarray(m0)**2>=v['level'])
        v['initial_hits']=int(sum(hit))
        # The empirical event includes time zero. Incorporate known immediate hits.
        a=np.array(v['conditional']);a[hit,:]=1.;v['conditional']=a.tolist()
    return curves
if __name__=='__main__':
    for a,w,k,o in [(1.,14.,7,False),(.25,10.,9,False),(.15,8.,7,True)]:
        f=signal(a,w,k,o)
        print(f)
        for H in (.125,.25,.425):
            u=transient(H,f['Q'],.5)
            z=joint(u,64,[.15,.35,.6],[80.,120.,160.],[0.])
            print(H,round(u['c'],4),round(u['g'],4),round(u['fixed'],3),round(u['C'],3),round(u['added'],3),
                  [(round(v['median'],2) if v['median'] else 0.,round(v['pop'][-1],3)) for v in z])
