"""Floating point search only. Kernel hazards coupled to Gaussian radii."""
import numpy as np
from scipy import special as sp
from decimal import Decimal
from pathlib import Path
from scipy.integrate import cumulative_simpson
from scipy.interpolate import CubicSpline
from math import pi
zz=np.linspace(14,-10,48001)
area=cumulative_simpson(-sp.log_ndtr(zz),x=-zz,initial=0)
tail=CubicSpline(zz[::-1],area[::-1])
def score(h):
    z=-sp.ndtri(np.maximum(-np.expm1(-h),1.e-45))
    z=np.where(h>20,sp.ndtri(np.exp(-h)),z)
    return (h*z+tail(z))
def gauss(n,b=1.):
    x,w=sp.roots_legendre(n)
    return (x+1)*(b/2),w*(b/2)
def mass(r,s):
    x=(1-r)/s
    y=-(1+r)/s
    return np.maximum(0,sp.ndtr(x)-sp.ndtr(y)-s/(r*np.sqrt(2*pi))*(np.exp(-.5*x*x)-np.exp(-.5*y*y)))

from scipy.optimize import linear_sum_assignment
def D(r,a,s):
    # radial primitive over layers with radius < a
    z=lambda x:np.exp(-.5*(x/s)**2)
    b=np.maximum(0,1-r)
    d=abs(1-r)
    v=np.minimum(a,b)
    u=np.minimum(1+r,np.maximum(d,a))
    c=np.sqrt(2/pi)/s**3
    m=sp.gammainc(1.5,.5*(v/s)**2)
    m=m-c*v**3*z(a)/3
    p2=(sp.gammainc(1.5,.5*(u/s)**2)-sp.gammainc(1.5,.5*(d/s)**2))/c
    p1=s*s*(z(d)-z(u))
    p3=s*s*(d*d*z(d)-u*u*z(u)+2*p1)
    A=1-r*r
    V=A*(u*u-d*d)/2+2*r*(u**3-d**3)/3-(u**4-d**4)/4
    return (m+c/(4*r)*(A*p1+2*r*p2-p3-z(a)*V)).clip(0,1)
def base(s,n,nr,nt,mode=5,alpha=1.):
    V=np.linspace(0,1,n+1)
    a=np.sqrt(2*sp.gammaincinv(.5*mode,V))*s
    a[-1]=20*s
    q,w=gauss(nr)
    r=np.r_[q,1+q*7*s]
    w=np.r_[w,w*7*s]
    wr=w*r*r*np.sqrt(2)*(36*pi)**(1/3)/s
    if mode==5:
        g=D(r[None,:],a[:,None],s)
        Y=n*np.diff(g,axis=0)
    assert np.max(abs(Y.mean(axis=0)-mass(r,s)))<1e-9
    ends=np.r_[-np.log1p(-V[:-1]),32]
    p,pw=gauss(nt)
    e=np.r_[ends[:-1],ends[-2]+np.array([.35,1,2,3.2,5,8,12,17]),32.]
    t=(e[:-1,None]+np.diff(e)[:,None]*p).ravel()
    wt=(np.diff(e)[:,None]*pw).ravel()*np.exp(-t)
    Z=np.maximum(0,np.minimum(t[:,None],ends[None,1:])-ends[None,:-1])
    return r,wr,t,wt,Z,Y
def fprime(h):
    return np.where(h>1,sp.ndtri(np.exp(-np.maximum(h,1e-15))),-sp.ndtri(np.maximum(-np.expm1(-h),1.e-32)))
def train(s,n,steps,nr=27,nt=4):
    r,wr,t,wt,Z,Y=base(s,n,nr,nt)
    W=wt[:,None]*wr
    def value(h):
        return (W*score(h)).sum()
    def evalU(U):return Z@U@Y
    U=np.full((n,n),.2/n)+.8*np.eye(n)
    h=evalU(U)
    for step in range(steps):
        grad=W*fprime(h)
        B=Z.T@grad@Y.T
        _,match=linear_sum_assignment(-B)
        L=np.eye(n)[match]
        dual=((L-U)*B).sum()
        if step in [0,3,10,30,100,300,900,steps-1]:
            print("FW",n,s,step,round(value(h),9),"linearization",round(value(h)+dual,9),flush=True)
        if dual<1e-8:break
        d=Z@Y[match]-h
        left,right=0.,1.
        for k in range(11):
            z=(left+right)/2
            if (W*d*fprime(h+z*d)).sum()>0:left=z
            else:right=z
        alpha1=(left+right)/2
        U+=alpha1*(L-U)
        h+=alpha1*d
    return U

def integer_matrix(U,balanced):
    """Match the archive rounding. Complete the final constraints exactly."""
    rows=[[Decimal("%.18e"%v) for v in row] for row in U]
    out=[]
    for row in rows[:len(rows)-int(balanced)]:
        a=[round(v*10**9) for v in row[:-1]]
        out.append(a+[10**9-sum(a)])
    if balanced:
        out.append([10**9-sum(col) for col in zip(*out)])
    assert all(min(row)>0 and sum(row)==10**9 for row in out)
    return np.array(out,dtype=np.int64)


if __name__=="__main__":
    n,s=50,.32
    U=train(s,n,70,23,3)
    archive=np.loadtxt(Path(__file__).with_name('allocation.txt'),dtype=np.int64)
    A=integer_matrix(U,True)
    print("largest integer difference on this platform",int(abs(A-archive).max()))
    print("diagnostic quadrature only")
    for nr,nt in ((23,3),(60,8),(132,6)):
        r,wr,t,wt,Z,Y=base(s,n,nr,nt)
        for label,V in [('search',A),('archive',archive)]:
            h=Z@(V*1.e-9)@Y
            print(label,nr,nt,round(wt@score(h)@wr,9),flush=True)

