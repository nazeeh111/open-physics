"""A floating diagnostic using all 552 sides and direct nodal differentiation."""
from fractions import Fraction
import sys,json
from pathlib import Path
import numpy as np
sys.path.insert(0,'proofs')
import model
from itertools import combinations_with_replacement
M=model.Model()
z=np.asarray([float(Fraction(t)) for t in json.loads(Path('proofs/stationary.json').read_text())])
p=z[-1]
z=z[:-1]
transcripts=json.loads(Path('proofs/transfer.json').read_text())
D=np.zeros(652)
for i,(node,j) in enumerate(M.labels):
    x=np.array(M.nodes[node][0][j],dtype=float)
    v=sum((np.array(col.get(node,(0,0,0)),dtype=float)*s for col,s in zip(M.invariants,z)),start=np.zeros(3))
    D[i]=x@v/(x@x)
frac=np.array
# Compute physical nodal displacement matrix from frames and parent labels.
def mapping(tag,order):
    local={index:t for t,index in enumerate(order)}
    Y=np.zeros((18,len(order)))
    for a,h in enumerate(M.tri[tag]):
        cols={h:1,**M.nodes[h][1]}
        for key,c in cols.items():
            for k,x in enumerate(M.nodes[key][0]):
                idx=local[M.lookup[key,k]]
                Y[3*a:3*a+3,idx]+=float(c)*np.array(x,dtype=float)
    return Y
# Independent Gaussian integration and vector calculus.
x,w=np.polynomial.legendre.leggauss(15)
x=(x+1)*.5
w=w*.5
u=np.repeat(x,len(x))
v=np.tile(x,len(x))*(1-u)
wt=np.outer(w,w).ravel()*(1-u)
L=np.column_stack((1-u-v,u,v))
def phi(L):
    a,b,c=L.T
    return np.column_stack((L*(2*L-1),4*a*b,4*b*c,4*c*a))
Phi=phi(L)
dp=lambda l:(phi(L+l)-phi(L-l))/2
a,b=dp(np.array([-1,1,0])),dp(np.array([-1,0,1]))
dirs=np.tile(np.eye(3),(6,1))
def modes(X):
    return X.repeat(3,axis=1)[:,:,None]*dirs
ps,ua,vb=modes(Phi),modes(a),modes(b)
# each pair of directions has derivative of cross product
E=np.cross(ua[:,:,None,:],vb[:,None,:,:])
E=E+E.swapaxes(1,2)
def patch(X):
    A=a@X
    B=b@X
    J=np.cross(A,B)
    length=np.linalg.norm(J,axis=1)
    unit=J/length[:,None]
    area=wt@length
    vol=np.einsum('i,ij,ij',wt,Phi@X,J)/3
    dJ=np.cross(ua,B[:,None,:])+np.cross(A[:,None,:],vb)
    da=np.einsum('nad,nd->na',dJ,unit)
    gradA=wt@da
    gradV=np.einsum('n,nad,nd->a',wt,ps,J)
    hA=np.einsum('n,nad,nbd->ab',wt/length,dJ,dJ)-np.einsum('n,na,nb->ab',wt/length,da,da)
    hA+=np.einsum('n,nd,nabd->ab',wt,unit,E)
    hV=np.einsum('n,nad,nbd->ab',wt,ps,dJ)
    hV=.5*(hV+hV.T)
    return vol,area,gradV,gradA,hV,hA
g=np.zeros(652)
ht=np.zeros((652,652))
F=0
for i,site in enumerate(model.O):
    ids=M.bycell[i]
    N=len(ids)
    local={index:k for k,index in enumerate(ids)}
    T=np.zeros((N,3))
    for k,j in enumerate(ids):
        node,axis=M.labels[j]
        if len(M.nodes[node][0])==3:T[k,axis]=1
    H=np.zeros((N,N))
    R=np.zeros((N,N))
    gv=np.zeros(N)
    ga=np.zeros(N)
    V,A=0,0
    pressure=1.52+(i<2)*p
    for tag,knots in M.tri.items():
        if tag[0]!=site:continue
        Y=mapping(tag,ids)
        XYZ=np.asarray(M.base[tag],dtype=float)+(Y@D[ids]).reshape(6,3)
        vol,area,gradV,gradA,hV,hA=patch(XYZ)
        V+=vol
        A+=area
        gv+=Y.T@gradV
        ga+=Y.T@gradA
        H+=Y.T@(.5*hA-pressure*hV)@Y
    for k,trial in zip(sorted(M.faces),transcripts):
        labels=M.byface[k]
        if not all(j in local for j in labels):continue
        vv=[j for j in labels if len(M.nodes[M.labels[j][0]][0])==3]
        Z=[]
        for j in labels:
            if j in vv[:3]:continue
            row=np.zeros(N)
            row[local[j]]=1
            if j in vv:row[local[vv[M.labels[j][1]]]]=-1
            Z.append(row)
        Z=np.stack(Z)
        RR=np.zeros((len(Z),len(Z)))
        RR[np.triu_indices(len(Z))]=np.array(trial,dtype=float)*1e-11
        RR+=np.triu(RR,1).T
        R+=(1 if k[0]==site else -1)*(Z.T@RR@Z)
    ht[np.ix_(ids,ids)]+=R
    g[ids]+=.5*ga-pressure*gv
    H+=R+np.outer(gv,gv)
    trerr=np.max(abs(H@T))
    minimum=np.linalg.eigvalsh(H+T@T.T)[0]
    print('cell',i,'min eig',minimum,'translation error',trerr,'V',V,flush=True)
    assert minimum>1e-4 and trerr<2e-12 and abs(V-1)<1e-12
    F+=A/8
print('full area %.16f, transfer sum %.2g, stationarity %.2g'%(F,np.max(abs(ht)),np.max(abs(g))))
assert np.max(abs(g))<1e-12 and np.max(abs(ht))<1e-12 and abs(F-5.288370813766873)<1e-13
