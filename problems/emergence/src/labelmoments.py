"""Gaussian tilt for independent population checks of the label-sorted flow."""
import numpy as np
from numpy.polynomial import Polynomial as Poly
from scipy.interpolate import CubicSpline
from scipy.special import roots_legendre,ndtr
import math
from labelclock import link,split,pdf

def correlation(f,m):
    """E[g(Z)g(S)] when Z and S are standard normal with correlation m."""
    m=np.asarray(m)
    a=f['a'];p=np.array(f['c']);D=(1.+a)**2-a*a*m*m
    v=(1.+a-a*m*m)/D
    b=m/D
    moments={(0,0):np.ones_like(m)}
    def M(i,j):
        if i<0 or j<0 or (i+j)%2:return 0.
        if (i,j) not in moments:
            if not i:moments[i,j]=(j-1)*v*M(0,j-2)
            else:moments[i,j]=(i-1)*v*M(i-2,j)+j*b*M(i-1,j-1)
        return moments[i,j]
    q=sum(p[i]*p[j]*M(2*i+1,2*j+1) for i in range(len(p)) for j in range(len(p)))
    return q/np.sqrt(D)
def skill(f,m,a,b):
    assert np.max(abs(m))<1.000001
    z=1.+a*a+b*b-2.*b*correlation(f,np.clip(m,-1.,1.))
    assert np.min(z)>-1.e-8
    return np.maximum(z,0.)
def quad(f,t,n):
    u,p=roots_legendre(n);xx=[];wt=[]
    limits=sorted(set(split(f,t).tolist()+[2.,4.,6.,8.,10.,12.]))
    for a,b in zip(limits,limits[1:]):
        z=(u+1.)*(b-a)/2.+a
        xx.append(z);wt.append((b-a)*p*pdf(z))
    return np.concatenate(xx),np.concatenate(wt)
def tilted(f,threshold,nz=22,nm=241):
    z,w=quad(f,threshold,nz)
    Y=link(z,f)[0]
    hi=np.abs(Y)>threshold
    pr=np.stack([w*(~hi),w*hi,w])
    p=pr.sum(1);pr/=p[:,None]
    P=Poly([0.,1.])
    G=sum(q*P**(2*i+1) for i,q in enumerate(f['c']))
    D=G.deriv()-f['a']*P*G
    grid=np.linspace(-1.,1.,nm)
    S=np.zeros((nm,3,29))
    Z=z[None,:];F=Y[None,:]
    def moments(m):
        cache={}
        U=1.-m*m;M=m*Z
        def moment(poly,degree):
            if degree not in cache:
                j=1.+degree*f['a']*U
                base=np.exp(-.5*degree*f['a']*M*M/j)/np.sqrt(j)
                cache[degree]=([base],M/j,U/j)
            g,x,v=cache[degree]
            if len(g)==1:g.append(g[0]*x)
            while len(g)<len(poly.coef):
                g.append(g[-1]*x+(len(g)-1)*v*g[-2])
            return sum(gi*ci for gi,ci in zip(g,poly.coef) if ci!=0.)
        def angle(poly,degree):
            return Z*moment(poly,degree)-m*moment(poly*P,degree)
        values=[F*moment(P,0),F*moment(G,1),moment(P*P,0),moment(P*G,1),moment(G*G,2),
           F*angle(Poly([1.]),0),F*angle(D,1),angle(P,0),angle(P*D,1),angle(G,1),angle(G*D,2)]
        for h in range(3):
            for s,q,num in [(F*F,Poly([1.]),0),(-2.*F,P,0),(-2.*F,G,1),(1.,P*P,0),(2.,P*G,1),(1.,G*G,2)]:
                values.append(s*moment(q*D**h,h+num))
        return np.asarray([v@pr.T for v in values]).transpose(1,2,0)
    for j in range(0,nm,40):S[j:j+40]=moments(grid[j:j+40,None])
    assert np.max(abs(S[:,2,1]-correlation(f,grid)))<1.e-8
    return dict(p=p.tolist(),grid=grid,values=S,interp=CubicSpline(grid,S))
if __name__=='__main__':
    from labelclock import propagate,signal
    for k,a,q in [(5,.65,1.24),(5,1.6,1.28),(7,1.6,1.35),(7,.82,1.42),(9,2.,1.4)]:
        f=signal(k,a);s=tilted(f,q,nz=26,nm=241)
        print('parameters',k,a,q,s['p'],flush=True)
        for eta in (.035,.065,.13):
            for reverse in [False,True]:
                z,y=propagate(s,eta,.70,220.,150.,reverse=reverse)
                r=skill(f,*z.T)
                m=[np.where(z[:,0]**2>=.5)[0],np.where(r<.1)[0]]
                print('eta',eta,'reverse',reverse,'phases',np.round(y[:,0],3),'risk %.5f'%r[-1],
                    'crossings',[round(i[0]*1.1,2) if len(i) else None for i in m],flush=True)
