"""Angular diffusion for a seeded constant-regression variance channel.

Population coefficients, Sylvester correction, and a conservative one-dimensional
forward solver. No fitted coefficient or training state is used by this module.
"""
import math
import numpy as np
from scipy.linalg import solve_banded,solve_sylvester
from scipy.special import ndtr
from scipy.integrate import solve_ivp
from varlaw import gauss,raw,Field,band,phi

def conditional(P,M,delta):
    """Conditional moments E[T^j V(m P + sqrt(1-m^2) T) | P], 0<=j<=4."""
    s=np.sqrt(np.maximum(1.-M*M,1.e-14))
    lo=(-band-M*P)/s;hi=(band-M*P)/s
    lp=phi(lo);hp=phi(hi)
    buf=[ndtr(hi)-ndtr(lo),lp-hp]
    for j in range(2,5):
        buf.append((j-1)*buf[-2]+lo**(j-1)*lp-hi**(j-1)*hp)
    return np.array([(1.+delta)*a-2.*delta*b for a,b in zip([1,0,1,0,3],buf)])

def moments(d,spec,r,P,p,cond):
    """Return radial and tangential drift, along and across tangent variances, and cross term."""
    g,l,b=[spec['c']*a for a in raw(r*P,spec['b'])]
    c=np.array([g,l*P]);cr=np.array([l*P,b*P*P])
    H=(c*p)@c.T;R=(cr*p)@c.T;Hr=R+R.T
    h=p@(l*l);hp=2.*p@(P*l*b)
    U=H+h*np.eye(2)
    dh=np.array([H[0,1],H[1,1]-h])/r
    alpha=np.linalg.solve(U,dh)
    Ar=solve_sylvester(H,H,Hr)
    v0,v1,v2,v3,v4=cond*p
    # Work with second moments packed as (11,12,22).
    j=v0@np.array([c[0]**2,c[0]*c[1],c[1]**2]).T
    A,B,D=H[0,0],H[0,1],H[1,1]
    op=np.array([[2*A,2*B,0],[B,A+D,B],[0,2*B,2*D]])
    packed=j@np.linalg.inv(op).T
    Cross=(v1@(l*c).T)@np.linalg.inv(U).T
    Ce=v2@(l*l)/(2*h);Cp=v0@(l*l)/(2*h)
    drift_r=-.5*(packed@np.array([Hr[0,0],2*Hr[0,1],Hr[1,1]])+hp*(Ce+(d-2)*Cp))
    drift_e=-Cross@dh
    # B_t = derivative of phi in direction t minus A_t phi.
    # In (b,u_n,u_e,u_q,...) coordinates the 3 pieces for tangent t are
    # a X_t, b X_j X_t - 1{j=t} y. The radial terms are ar and b_r X_j.
    a=np.array([l,b*P])-alpha[:,None]*l
    y=alpha@c
    ar=cr-Ar@c
    br=b*P-hp*l/(2*h)
    def quad(x,z):
        return np.array([x[0]*z[0],x[0]*z[1]+x[1]*z[0],x[1]*z[1]])
    def dot(v,x):
        return np.sum(v*x,axis=1)
    def diag(v):
        return dot(v@quad(a,a).T,packed)+(d-2)*Cp*(v@(b*b))
    def mix(v,x):
        return dot(v@x.T,Cross)
    along=diag(v2)+2*(mix(v3,b*a)-mix(v1,y*a))+Ce*(v4@(b*b)-2*(v2@(b*y))+v0@(y*y))
    across=diag(v0)+2*mix(v1,b*a)+Ce*(v2@(b*b))+Cp*(v0@(2*b*b-2*b*y+y*y))
    en=dot(v1@quad(a,ar).T,packed)+mix(v2,br*a)+mix(v2,b*ar)-mix(v0,y*ar)
    en+=Ce*((v3@(b*br))-(v1@(y*br)))+(d-2)*Cp*(v1@(b*br))
    return np.array([drift_r,drift_e,along,across,en])

def rates(b,a,dx):
    """Positive nearest-neighbor rates matching a local exponential slope."""
    assert a.min()>=-1.e-12
    diff=np.maximum(a,0.)/(2.*dx*dx)
    speed=b/dx
    mild=np.abs(speed)<40*diff
    # sym = (1/2)|speed| coth(|speed|/(2 diff))
    sym=np.abs(speed)/2.
    ok=mild&(speed!=0.)
    sym[ok]=.5*speed[ok]/np.tanh(.5*speed[ok]/diff[ok])
    sym[speed==0.]=diff[speed==0.]
    right=np.maximum(0.,sym+.5*speed);left=np.maximum(0.,sym-.5*speed)
    right[-1]=left[0]=0.
    return left,right

def tables(d,spec,delta,nx=256,nq=120,nr=16):
    x,p=gauss(nq)
    m=np.arange(nx+1)/nx
    cond=conditional(x,m[:,None],delta)
    def at(r):
        f=moments(d,spec,r,x,p,cond)
        assert f[2:4].min()>0
        return f
    radii=np.linspace(.70,1.02,nr+1)
    vals=np.array([at(r) for r in radii])
    return radii,vals

def solve(d,spec,delta,step,m0,times,levels,mesh=None,nx=256,hmax=.005,nq=120,nr=16,mode='full'):
    """Approximation with radius driven along the m=0 path.

    full adds the Itô change of coordinates due to the computed row covariance.
    noise retains this correction and diffusion but omits the anisotropic velocity.
    uncorrected omits the curvature term. All effects use the same step size.
    """
    if mesh is None:mesh=tables(d,spec,delta,nx,nq,nr)
    rr,tab=mesh
    f=Field(d,spec,delta,nq)
    r=solve_ivp(lambda t,z:[f(t,[z[0],0])[0]],(0.,times[-1]),[1.],rtol=2.e-9,atol=1.e-11,dense_output=True)
    assert r.success and np.min(r.y)>rr[0] and np.max(r.y)<rr[-1]
    x=np.arange(-nx,nx+1)/nx;s=np.sqrt(np.maximum(0.,1-x*x))
    dx=1./nx
    j=nx+nx*m0;i=int(j)
    v=np.zeros((2*nx+1,1+3*len(levels)))
    v[i]=1.-(j-i);v[i+1]=j-i
    v[:,2::3]=0.;v[:,3::3]=0.
    jx=(x*x)[:,None]>=np.array(levels)[None,:]
    out=[];prev=0.;prob=[];slope=[];quantiles=[]
    ab=np.zeros((3,len(x)))
    for t in times:
        count=int(np.ceil((t-prev)/hmax-1.e-9))
        dt=(t-prev)/count
        mid=r.sol(prev+(np.arange(count)+.5)*dt)[0]
        for R in mid:
            q=(R-rr[0])/(rr[1]-rr[0])
            k=int(q)
            _,e,a,c,en=(k+1-q)*tab[k]+(q-k)*tab[k+1]
            def reflect(y,par=1.):
                return np.concatenate([par*y[:0:-1],y])
            e=reflect(e,-1.);a=reflect(a);c=reflect(c);en=reflect(en,-1.)
            drift=s*e/R if mode!='noise' else np.zeros_like(s)
            if mode!='uncorrected':
                drift-=step*(.5*x*(a+(d-2)*c)+s*en)/(R*R)
            var=step*s*s*a/(R*R)
            l,u=rates(drift,var,dx)
            ab[0,1:]=-dt*l[1:];ab[1]=1.+dt*(l+u);ab[2,:-1]=-dt*u[:-1]
            v=solve_banded((1,1),ab,v,check_finite=False,overwrite_b=True)
        prev=t
        a0=v[:,1::3];a1=v[:,2::3];a2=v[:,3::3]
        b0=np.where(jx,0.,a0+a1+a2);b1=np.where(jx,a0,0.);b2=np.where(jx,a1,0.)
        a0[:]=b0;a1[:]=b1;a2[:]=b2
        p=v[:,0]
        assert abs(p.sum()-1.)<1.e-9 and v.min()>-1.e-13
        y=x@p;second=(x*x)@p
        out.append([float(r.sol(t)[0]),float(y),float(second),float(.5+2*(np.arcsin(x)**2)@p/math.pi**2)])
        prob.append(np.maximum(0.,1.-(a0+a1+a2).sum(0)).tolist())
        quantiles.append(x[np.searchsorted(np.cumsum(p),[.1,.5,.9])].tolist())
        slope.append(float(drift[nx+1]/dx))
    return dict(path=out,hit=prob,quantiles=quantiles,linear=slope)
