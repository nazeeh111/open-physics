"""Independent true geometry and Gaussian-rule spot tests. No proof depends on these."""
import sys, itertools, json
from pathlib import Path
import numpy as np
sys.path.insert(0, 'proofs')
import certificate as cc
import strain
import model
from fractions import Fraction
O=np.asarray(cc.O,dtype=np.int64)
t=2.**(1/3)
a15=O/2
weights=np.array([0,0]+[1.25-t]*6)
press=t*t*(-1+2*np.sqrt(5)-4*np.sqrt(6)/3)
def arr(x):
    return np.array(x,dtype=float)
def dot(x,y):
    return np.sum(x*y,axis=-1)
def canonical(i):
    # Independent simple-polytope reconstruction, lexicographic order of offsets.
    K=[(j,n) for n in itertools.product(range(-1,2),repeat=3) for j in range(8)
            if 0<sum((O[j]+4*np.array(n)-O[i])**2)<=6]
    j=np.array([j for j,k in K])
    n=np.array([k for j,k in K],dtype=int)
    r=(O[j]-O[i])/2+2*n
    normals=2*r
    l=dot(r,r)+weights[i]-weights[j]
    tris=[]
    points=[]
    for tri in itertools.combinations(range(len(j)),3):
        sub=normals[list(tri)]
        if abs(np.linalg.det(sub))<1e-8:continue
        v=np.linalg.solve(sub, l[list(tri)])
        if (normals@v-l).max()<1e-8:
            points.append(v)
            tris.append(tri)
    points=arr(points)
    assert len(tris)==(20 if i<2 else 24)
    fans=[]
    for f,normal in enumerate(normals):
        ids=np.array([k for k,tri in enumerate(tris) if f in tri])
        centered=points[ids]-points[ids].mean(axis=0)
        x=centered[0]/np.linalg.norm(centered[0])
        y=np.cross(normal,x)
        y/=np.linalg.norm(y)
        order=ids[np.argsort(np.arctan2(centered@y,centered@x))]
        fans.extend([(order[0],a,b) for a,b in zip(order[1:-1],order[2:])])
    return i,j,n,r,np.array(tris),np.array(fans)
stars=[canonical(i) for i in range(8)]
def action(tau,fields,L=None,E=None):
    if L is None:L=np.zeros((3,3))
    if E is None:E=np.zeros((3,3))
    B=np.eye(3)+tau*L
    ev,R=np.linalg.eigh(tau*E)
    phys=(R*np.exp(ev))@R.T
    result=np.zeros(3)
    m=len(fields)
    for k in range(m):
        for i,j,n,r,tris,fans in stars:
            s=a15[i]+np.array([2*k,0,0])
            ns=s+r
            ci=tau*fields[k,i]
            cj=tau*fields[(k+n@[1,2,1])%m,j]
            def score_coeff(s,h,j):
                return s@B+h[...,:3], -.5*dot(s@B,s)-dot(h[...,:3],s)+.5*weights[j]+.4*h[...,3]
            p,g=score_coeff(s,ci,i)
            q,h=score_coeff(ns,cj,j)
            A=(q-p)[tris]
            b=(g-h)[tris]
            coords=np.linalg.solve(A,b[...,None]).squeeze(-1)-s
            p,q,r0=np.moveaxis((coords@phys)[fans],1,0)
            S=np.linalg.norm(np.cross(q-p,r0-p),axis=1).sum()/2
            V=dot(p,np.cross(q,r0)).sum()/6
            result+=np.array([S,V if i<2 else 0,S-press*(i<2)*(V-1)+(V-1)**2])
    return result
def checkfd(fields,expect,L=None,E=None):
    h=0.0008
    f=lambda a:action(a,fields,L,E)[2]
    v=f(0)
    H=lambda h:(f(h)+f(-h)-2*v)/h**2
    actual=(4*H(h/2)-H(h))/3
    print('FD test: expected %.11f got %.11f rel.err %.2g'%(expect,actual,abs((expect-actual)/expect)),flush=True)
    assert abs(actual-expect)<5e-6*abs(expect)
fields=np.zeros((1,8,4))
fields[0,:2,3]=2.5
d=(action(1e-6,fields)-action(-1e-6,fields))/(2e-6)
print('intercept derivative',d,'predicted',6*t*t*np.array([press,1,0]),flush=True)
assert np.max(np.abs(d-6*t*t*np.array([press,1,0])))<1e-7
rad=np.kron([1,np.sqrt(5),np.sqrt(6)],[1,t,t*t])
rng=np.random.default_rng(23942)
X=arr(cc.check())@rad
def matrix(v,n):
    A=np.zeros((n,n))
    A[np.triu_indices(n)]=v
    return A+A.T-np.diag(np.diag(A))
fields=rng.normal(size=(3,8,4))*.1
total=0
for i,count,n,off,piv in [(0,2,45,0,[0,1,2,3]),(2,6,53,1035,[0,1,3,4])]:
    C=matrix(X[off:off+n*(n+1)//2],n)
    js=np.array([j for j,N in cc.sites(i)])
    N=arr([N for j,N in cc.sites(i)])
    interp=np.column_stack((N,np.ones(len(js))))
    for perm,sgn,acts in cc.GROUP:
        R=np.eye(3)[list(perm)]*arr(sgn)[:,None]
        s=(N+O[i])@R.T+O[acts[0]]
        labels=np.array(acts)[js]
        shift=((s-O[labels])/4).astype(int)@[1,2,1]
        for k in range(3):
            vals=fields[(k+shift)%3,labels]
            slopes=(vals[:,:3]-vals[0,:3])@R
            res=vals[:,3]-interp@np.linalg.solve(interp[piv],vals[piv,3])
            y=np.array([v for j in range(1,len(js)) for v in [*slopes[j],*(() if j in piv else (res[j],))]])
            total+=count/48*(y@C@y)
checkfd(fields,total)
A=arr(strain.strain_matrix())@rad
q=rng.normal(size=38)*.1
fields=np.zeros((1,8,4))
fields[0,1:]=q[:28].reshape(7,4)
mat=lambda a,b,c,d,e:arr([[a,c,d],[c,b,e],[d,e,-a-b]])
checkfd(fields,q@A@q,mat(*q[28:33]),mat(*q[33:38]))
print('Flat diagnostics passed',flush=True)
