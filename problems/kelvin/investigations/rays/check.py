"""Numerical checks for the tangent-ball calculation and the moving-wall rule.

Run from the Kelvin root with the project scientific Python interpreter.
Projection, transfer from Poisson to Haar and the limiting theorem are analytic.
"""
from math import pi, sqrt, atan, lgamma, exp
import numpy as np

M=1+sqrt(2)*atan(sqrt(2))
step=2/(3*M)


def energy():
    z,w=np.polynomial.legendre.leggauss(64)
    s=(z+1)/2
    phi=1+s*(np.sqrt(2)*np.arctan(np.sqrt(2)*s)-M)
    deriv=np.sqrt(2)*np.arctan(np.sqrt(2)*s)-M+2*s/(1+2*s*s)
    d=phi-s*deriv
    assert abs((w/2)@(deriv**2+2*d**2)-M)<1.e-13
    assert abs((w/2)@deriv+1)<1.e-13
    assert np.allclose(d,1/(1+2*s*s),atol=1.e-14,rtol=0)
    print("energy %.12f   limiting saving %.12f"%(M,sqrt(2)/(12*M)))


def jacobians(rng):
    count=0
    for n in (2,3,5,9,17):
        for i in range(160):
            direction=rng.uniform(0,2*pi)
            a=rng.uniform(0,.25)*np.array([np.cos(direction),np.sin(direction)])
            a=np.pad(a,(0,n-2))
            wall=np.eye(n)[:,1:]
            grad_h=rng.normal(size=n-2)
            if n>2:
                grad_h*=np.sqrt(2)*rng.random()/np.linalg.norm(grad_h)
            s=rng.random()
            deriv=sqrt(2)*atan(sqrt(2)*s)-M+2*s/(1+2*s*s)
            grad=np.r_[deriv,grad_h/(1+2*s*s)]
            u=wall+step*np.outer(a,grad)
            square=(1+step*deriv*a[1])**2+step**2*a[0]**2*(grad@grad)
            assert abs(np.linalg.det(u.T@u)-square)<3.e-14
            count+=1
    print("Jacobian Gram determinants",count)


def random_directions(rng,n,k):
    # Coordinates on the span of three existing sites. The residual norm is implicit.
    x=rng.standard_normal((k,3))
    return x/np.sqrt((x*x).sum(1)+rng.chisquare(n-3,size=k))[:,None]


def norm2(x):
    return np.einsum("ij,ij->i",x,x)


def dot(x,y):
    return np.einsum("ij,ij->i",x,y)


def unit(x):
    return x/np.sqrt(norm2(x))[:,None]


def rays(n,k,rng,limit=256):
    # Work in units of R, the distance from the contact point to each of
    # its two closest sites. The origin site is represented by p0.
    t=rng.exponential(size=k)
    p0=np.zeros((k,3));p0[:,0]=1
    # The tilt 1 - p0.p1 changes the beta parameters of q² by (1,0).
    q2=rng.beta((n+1)/2,(n-1)/2,size=k)
    p1=np.column_stack((1-2*q2,2*np.sqrt(q2*(1-q2)),np.zeros(k)))
    p2=random_directions(rng,n,k)
    p2[:,2]=np.sqrt(1-norm2(p2[:,:2]))
    volume=t+rng.exponential(size=k)
    delta=np.log(volume/t)
    p2*=np.exp(delta/n)[:,None]
    e1=unit(p1-p0)
    v=p2-p0
    e2=unit(v-dot(v,e1)[:,None]*e1)
    rho=np.expm1(2*delta/n)/(2*dot(v,e2))
    y=rho[:,None]*e2
    radius2=norm2(p0-y)
    edges=[e1,unit(p2-p1),unit(p0-p2)]
    lam=1.5+np.sqrt((sum(dot(z,e1)**2 for z in edges)-1.5)**2+
                   sum(dot(z,e1)*dot(z,e2) for z in edges)**2)
    w2=norm2(sum(edges))
    marked=(w2<=.25**2)&(lam<=1.6)
    D=step-step**2*lam*M/(2*(1-step*M*np.sqrt(w2)))
    assert np.all(D[marked]>0)
    # The observation is set to zero if a further site obstructs it or
    # the finite list below cannot certify clearance.
    todo=np.flatnonzero(marked)
    for _ in range(limit):
        if not len(todo):
            break
        volume[todo]+=rng.exponential(size=len(todo))
        d=np.exp(np.log(volume[todo]/t[todo])/n)
        near=d<1+4*rho[todo]
        d=d[near]
        todo=todo[near]
        if not len(todo):
            break
        b=random_directions(rng,n,len(todo))*d[:,None]
        residual=np.maximum(0,d*d-norm2(b))
        gap=norm2(b-y[todo])+residual-radius2[todo]
        den=np.zeros_like(d)
        for a in (p0,p1,p2):
            diff=b-a[todo]
            N=dot(diff,e1[todo])**2+dot(diff,e2[todo])**2
            V=norm2(diff)+residual-N
            den=np.maximum(den,np.maximum(N,V/2))
        ok=gap>2*rho[todo]*np.sqrt(den)
        marked[todo[~ok]]=False
        todo=todo[ok]
    might=marked.copy()
    marked[todo]=False
    wt=t**(1-1/n)/np.sqrt(q2)
    baseline=exp(lgamma(2-1/n)+lgamma(n/2)+lgamma(n)-lgamma((n+1)/2)-lgamma(n-.5))
    assert abs(wt.mean()-baseline)<7*wt.std()/sqrt(k)
    saving=wt*marked*D*w2*n/3
    other=wt*might*D*w2*n/3
    assert np.all(other>=saving)
    print("%6d  %10.7f  %10.7f   %7.4f   %.7f   %.7f   %.7f"%
          (n,baseline,wt.mean(),marked.mean(),saving.mean(),other.mean(),saving.std()/sqrt(k)))


if __name__=="__main__":
    energy()
    rng=np.random.default_rng(20270101)
    jacobians(rng)
    print("Poisson diagnostics, 40000 rays per dimension")
    print("     n     formula     sampled   active     n gain lo   n gain hi   std error")
    for n in (5,10,25,100,400,1600,6400,25600,102400):
        rays(n,40000,rng)

