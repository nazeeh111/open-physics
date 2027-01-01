"""Population calculations for a single label-sorted buffer, followed by fresh iid SGD."""
import math
import numpy as np
from scipy.special import genlaguerre,roots_hermitenorm,roots_legendre,ndtr
from scipy.optimize import brentq
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline

def signal(k,decay):
    assert k>=3 and k%2==1 and decay>0
    p=genlaguerre((k-1)//2,.5)
    coeff=p.c[::-1]*((1.+decay)/2.)**np.arange(len(p.c))
    # E[z^2 L(z^2)^2 exp(-a z^2)] by elementary Gaussian moments
    moments=[1./math.sqrt(1.+2*decay)]
    for j in range(k):moments.append((2*j+1)*moments[-1]/(1.+2*decay))
    var=float(np.convolve(coeff,coeff)@moments[1:])
    scale=var**-.5
    return dict(k=k,a=decay,c=(coeff*scale).tolist())

def link(z,f):
    z2=z*z;t=np.exp(-f['a']*z2/2.)
    q=np.polynomial.polynomial.polyval(z2,f['c'])
    dq=np.polynomial.polynomial.polyval(z2,np.polynomial.polynomial.polyder(f['c']))
    return t*z*q,t*((1.-f['a']*z2)*q+2*z2*dq)
def pdf(z):
    return np.exp(-z*z/2.)/np.sqrt(2*math.pi)
def split(f,threshold):
    q=np.linspace(0.,13.,13001)
    z=abs(link(q,f)[0])-threshold
    change=np.flatnonzero(z[1:]*z[:-1]<0)
    roots=[brentq(lambda t:abs(link(t,f)[0])-threshold,q[j],q[j+1]) for j in change]
    return np.asarray([0.,*sorted(roots+q[z==0.].tolist()),13.])
def quadrature(f,threshold,nq):
    root=split(f,threshold);u,p=roots_legendre(nq)
    nodes=[];weights=[];group=[]
    for a,b in zip(root,root[1:]):
        z=(u+1.)*(b-a)/2.+a
        nodes.append(z);weights.append((b-a)*pdf(z)*p)
        group.append(abs(link(z,f)[0])>threshold)
    z,w,h=tuple(np.concatenate(r) for r in [nodes,weights,group])
    assert abs(w.sum()-1.)<1.e-10
    return z,w,h
def moments(f,threshold,nq=32):
    z,w,hi=quadrature(f,threshold,nq)
    Y,_=link(z,f)
    def group(G):
        p=w@G
        return [p,(w*G)@(z*Y)/p,(w*G)@(z*z)/p,(w*G)@(Y*Y)/p]
    return np.array([group(~hi),group(hi)])
def fields(f,cutoff,nz=26,nt=52,nm=121):
    # Shared quadrature grid. Fold the positive and negative halves of the teacher.
    z,w,high=quadrature(f,cutoff,nz);Z=z[:,None];Y=link(Z,f)[0]
    n,p=roots_hermitenorm(nt);p/=np.sqrt(2.*np.pi)
    P=n[None,:]
    grid=np.linspace(-1.,1.,nm)
    weights=w[:,None]*p[None,:]
    masks=np.array([weights*(~high[:,None]),weights*high[:,None],weights])
    probs=masks.sum(axis=(1,2))
    assert probs.min()>.001 and abs(probs[-1]-1.)<2.e-11
    normed=masks.reshape(3,-1)/probs[:,None]
    A=[]
    for m in grid:
        s=m*Z+math.sqrt(max(0.,1.-m*m))*P
        e=Z-m*s
        g,gp=link(s,f)
        base=[Y*s,Y*g,s*s,g*s,g*g,Y*e,Y*gp*e,s*e,s*gp*e,g*e,g*gp*e]
        terms=[np.broadcast_to(z,base[0].shape)*q for q in [1.,gp,gp*gp] for z in [Y*Y,-2.*Y*s,-2.*Y*g,s*s,2.*s*g,g*g]]
        A.append(normed@np.asarray(base+terms).reshape(29,-1).T)
    x=np.array(A)
    return dict(p=probs.tolist(),grid=grid,values=x,interp=CubicSpline(grid,x))
def vel(state,u,H,c,rate=1.):
    m,a,b=state
    A1=H[0]-a*H[2]-b*H[3]
    A2=H[1]-a*H[3]-b*H[4]
    drift=a*(H[5]-a*H[7]-b*H[9])+b*(H[6]-a*H[8]-b*H[10])
    W=H[11:].reshape(3,6)@np.array([1.,a,b,a*a,a*b,b*b])
    trace=np.array([a*a,2.*a*b,b*b])@W
    return np.array([drift-.5*c*m*trace,A1,u*u*A2])*rate
def propagate(tab,c,u,total,prefix,reverse=False,m0=0.,a0=1.,b0=0.,grid=None,counts=None):
    # Express the learned coefficient as b=gamma times its parameter.
    p=tab['p'][0] if counts is None else counts
    if grid is None:grid=np.linspace(0,total,201)
    x=np.array([m0,a0,b0]);values=[x.copy()];tt=[];states=[];old=0.
    L=[(0,prefix*p),(1,prefix*(1.-p))]
    if reverse:L=L[::-1]
    L.append((2,total-prefix))
    for j,length in L:
        if length<=1.e-12:continue
        def rhs(t,x):
            m=x[0];b=tab['interp'](np.clip(m,-1.,1.))[j]
            return vel(x,u,b,c)
        res=solve_ivp(rhs,(0.,length),x,dense_output=True,method='DOP853',rtol=1.e-9,atol=3.e-11)
        assert res.success and abs(res.y[0]).max()<1.00001
        x=res.y[:,-1]
        idx=(grid>=old-1.e-10)&(grid<=old+length+1.e-10)
        if len(tt):idx&=(grid>tt[-1]+1.e-10)
        tt.extend(grid[idx]);states.extend(res.sol(grid[idx]-old).T)
        values.append(x.copy())
        old+=length
    S=np.asarray(states)
    np.testing.assert_allclose(tt,grid,atol=1.e-8)
    assert abs(S[:,0]).max()<1.000001
    S[:,0]=np.clip(S[:,0],-1.,1.)
    return S,np.array(values)
def risk(tab,m,a,b):
    q=tab['interp'](np.clip(m,-1.,1.))[...,2,1]
    return 1.+a*a+b*b-2*b*q
if __name__=='__main__':
    for k,a,cut in [(5,.65,1.24),(5,.80,1.3),(5,1.6,1.28),(7,.82,1.42),(7,1.6,1.35),(9,2.,1.4)]:
        f=signal(k,a);mom=moments(f,cut);print(k,a,cut,np.round(mom,3),flush=True)
        tab=fields(f,cut,22,72,97)
        for eta in (.025,.07,.13):
            for u in (.25,.5,.9):
                S,W=propagate(tab,eta,u,240.,150.)
                loss=risk(tab,*S.T)
                print(k,a,'c=%.3f u=%.2f'%(eta,u),'m',np.round(W[1:,0],3),
                       'risk end %.4f min %.4f'%(loss[-1],loss.min()),'t .9',next((int(i*1.2) for i,l in enumerate(loss) if l<.1),None),flush=True)
