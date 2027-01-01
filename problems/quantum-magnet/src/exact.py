"""Independent checks of the closed forms in the cooling manuscript.

All matrix identities through the final Pauli-gain map use exact integers.
The spectral formulas are then compared against data from two independent
dynamical solvers. No code from either solver is imported.
"""
from itertools import combinations
import json
from math import exp, expm1, log, sqrt
from pathlib import Path
import numpy as np
from scipy.optimize import brentq
ROOT=Path(__file__).resolve().parents[1]
GAIN3=np.array([
    [0,0,0,4,0,0], [0,0,0,0,4,0], [0,0,0,4,4,0],
    [36,0,18,9,9,9], [0,36,18,9,9,9], [0,0,0,10,10,18]],dtype=object)
def exchange_certificate():
    # Columns of V give a real basis of the singlet space. R is given
    # the same non-orthonormal basis. Matrices on R use metric G.
    def eps(a,b):return b-a
    V=np.array([[eps(a,b)*eps(c,d),eps(a,c)*eps(b,d)]
                for k in range(16) for a,b,c,d in [[(k>>j)&1 for j in range(4)]]],dtype=object)
    G=V.T@V
    assert np.array_equal(G,[[4,2],[2,4]])
    I=np.eye(16,dtype=object);Ir=np.eye(2,dtype=object);E=np.kron(Ir,I)
    def physical(i,j):
        def swap(k): return k^((((k>>i)^(k>>j))&1)*((1<<i)|(1<<j)))
        return I[:,[swap(k) for k in range(16)]]
    S=[physical(i,j) for i,j in combinations(range(4),2)]
    def rep(s):
        r=(np.array([[2,-1],[-1,2]],dtype=object)@V.T@s@V)//6
        assert np.array_equal(V@r,s@V)
        return r
    K=np.kron(Ir,sum(S))
    C=sum(np.kron(rep(s),s) for s in S)
    Gfull=np.kron(G,I)
    assert np.array_equal(C.T@Gfull,Gfull@C)
    assert np.array_equal(K@C,C@K)
    # Joint projectors multiplied by D; no roundoff or modular arithmetic.
    D=864
    P0=(K-2*E)@(K-6*E)     # 12 times spin-zero projector
    P1=-K@(K-6*E)           # 8 times spin-one projector
    P2=K@(K-2*E)            # 24 times spin-two projector
    Q=[P0@C@(C+6*E),P0@C@(C-6*E),2*P0@(36*E-C@C),
       27*P1@(2*E+C),27*P1@(2*E-C),36*P2]
    ranks=[1,1,2,9,9,10]
    specs=[(0,6),(0,-6),(0,0),(2,2),(2,-2),(6,0)]
    assert np.array_equal(sum(Q),D*E)
    for q,(a,b),r in zip(Q,specs,ranks):
        assert np.array_equal(K@q,a*q) and np.array_equal(C@q,b*q)
        assert np.array_equal(q@q,D*q) and np.array_equal(Gfull@q,q.T@Gfull)
        assert q.trace()==D*r
    # In this coordinate system the unnormalized Bell ket has columns
    # V G^-1. The coordinate bra is obtained by multiplying by Gfull.
    ket=(V@np.array([[2,-1],[-1,2]],dtype=object)).T.reshape(-1,1)
    assert (ket.T@Gfull@ket)[0,0]==72
    assert np.array_equal(12*ket@ket.T@Gfull,Q[0])
    # Conjugation by Y equals minus conjugation on both sides by XZ.
    axes=[]
    for i in range(4):
        X=np.kron(Ir,I[:,[k^(1<<i) for k in range(16)]])
        Z=np.kron(Ir,np.diag(np.array([1-2*((k>>i)&1) for k in range(16)],dtype=object)))
        axes.extend([X,Z,X@Z])
    for j,q in enumerate(Q):
        out=sum(A@q@A.T for A in axes)
        assert np.array_equal(3*out,sum(GAIN3[j,i]*v for i,v in enumerate(Q)))
    for i in range(6):
        assert sum(GAIN3[:,i])==36
        for j in range(6):assert GAIN3[i,j]*ranks[j]==GAIN3[j,i]*ranks[i]
    # Check the projected generator coefficient by coefficient in 1,u,w.
    project=np.array([[1,-1,0,0,0,0],[0,0,0,1,-1,0],[1,1,-1,0,0,0]],dtype=object)
    for u,w in [(0,0),(1,0),(0,1)]:
        v=1-u
        doubled={0:1,2:2*u,-2:2*v,4:2*w,-4:2*(1-w)}
        T=np.array([[doubled.get(a-b,0)*GAIN3[i,j] for j,(b,_) in enumerate(specs)]
                     for i,(a,_) in enumerate(specs)],dtype=object)
        T-=np.diag(T.sum(axis=0))
        R=np.array([[-72*u,8*v,0],[72*u,-18-16*v-20*w,0],[0,0,-72*u]],dtype=object)
        assert np.array_equal(project@T,R@project)
    return dict(scale=D,ranks=ranks,spectrum=specs,gain_times_3=GAIN3.tolist(),exact=True)
def heat(B):return exp(-B)/(1+exp(-B))
def tetra(B,t):
    u=heat(2*B/3);v=1-u
    q=sqrt(36-128*u*v)
    A=(18-24*u)/q
    C=(108-336*u+272*u*u)/(q*q)
    slow=128*u*v/(6+q)
    return (1+(3-C)*exp(-6*t)+(C+A)*.5*exp(-slow*t)+(C-A)*.5*exp(-(6+q)*t))/4
def exchange(B,t):
    u=heat(B/3);v=1-u;w=heat(2*B/3)
    a=12*u;b=4*v/3;c=3+8*v/3+10*w/3
    q=sqrt((a-c)**2+4*a*b)
    fast=(a+c+q)/2;slow=a*(c-b)/fast
    delt=-exp(-slow*t)*expm1(-q*t)/q
    x=exp(-fast*t)+(fast-a)*delt
    y=a*delt;z=exp(-a*t)
    return (1+2*x+y+z)/4
def check():
    def load(f):return json.loads((ROOT/'runs'/(f+'.json')).read_text())
    def compare(f,rows,times,key,scale=1):
        errors=[abs(f(r[key]*scale,t)-a) for r in rows for t,a in zip(times,r['Fe'],strict=True)]
        return {'count':len(errors),'max_error':max(errors)}
    test=load('exchange')
    ex=[compare(exchange,r['records'],r['times'],'budget',r['scale']) for r in test['scans']]
    data=load('tetra')
    th=compare(tetra,data['scans'],data['times'],'budget')
    c=load('compact')
    row=next(x for x in c['curves'] if x['name']=='tetra')
    label=compare(tetra,row['scans'],c['times'],'betaJ')
    assert max(e['max_error'] for e in ex+[label])<3.e-12
    # Original generic exponential can accumulate roundoff at long times.
    assert th['max_error']<5.e-10
    comp={}
    for name,f,scale in [('tetra',tetra,1.),('exchange',exchange,1.),('exchange_pauli',exchange,2/3)]:
        comp[name]=dict(Fe40=f(16*scale,40),
              t90=brentq(lambda t:f(16*scale,t)-.9,0,1000),
              beta90=brentq(lambda B:f(B*scale,40)-.9,0,80))
    lim=brentq(lambda t:(1+2*exp(-156*t/17)+exp(-12*t))/4-.90,0,1,xtol=1e-16)
    for B in [160.,400.,800.]:
        assert abs(tetra(B,exp(2*B/3)*(3/32)*log(15/13))-.9)<2e-13
        value=exchange(B,exp(B/3)*lim)
        assert abs(value-.9)<2e-13,(B,value,lim)
    return dict(full_exchange=ex,tetra_ode=th,tetra_label=label,
                exchange_low_T_t90=lim,comparisons=comp)
if __name__=='__main__':
    data={'certificate':exchange_certificate(),**check()}
    print(json.dumps(data,indent=2))
    (ROOT/'runs'/'exact.json').write_text(json.dumps(data,indent=2)+'\n')
