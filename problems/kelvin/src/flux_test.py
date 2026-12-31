"""Scout the matrix of chamber-volume errors in interpolation, on a curved physical mesh."""
import numpy as np
import json,base64
from pathlib import Path
from scipy.linalg import null_space
def mesh(n=2):
    d=json.load(open('visual/models.json'))['S']
    X=np.frombuffer(base64.b64decode(d['patch']),dtype='<f4').astype(float).reshape(-1,45,3)
    ix=[];T=[(a,b) for a in range(9) for b in range(9-a)]
    g=8//n;assert g*n==8
    for i,(a,b) in enumerate(T):
        if a%g or b%g or a+b==8:continue
        ix.append([i,T.index((a+g,b)),T.index((a,b+g))])
        if a+b<8-g:ix.append([T.index((a+g,b+g)),T.index((a,b+g)),T.index((a+g,b))])
    U=[];k=0
    for i,j,t,n in d['faces']:
        p=X[k:k+n,ix,:].reshape(-1,3,3);k+=n
        I=np.array(d['sites'][i]);J=np.array(d['sites'][j])+2*np.array(t)
        V=np.cross(p[:,1]-p[:,0],p[:,2]-p[:,0]);a=np.linalg.norm(V,axis=1)
        N=V*np.sign(V@(J-I))[:,None]/a[:,None]
        U.append((i,j,p.mean(axis=1)-I,p.mean(axis=1)-J,N,a/2))
    return U
def setup(theta,q=.9,n=1):
    theta=np.array(theta,dtype=float);theta/=np.linalg.norm(theta)
    U=mesh(n)
    r=np.pi/2*q
    p=np.eye(8)
    p[2::2]=np.tile([1.,1.],3)[:,None][:3]*p[2::2]
    inv=p[[0,1,3,2,5,4,7,6]]
    plus=(p+inv)/2;minus=(p-inv)/2
    l=np.hstack([a@theta for i,j,a,b,N,w in U]);m=np.hstack([b@theta for i,j,a,b,N,w in U])
    N=np.vstack([c[-2] for c in U])
    w=np.hstack([c[-1] for c in U])
    I=np.vstack([np.tile(p[i],(len(a),1)) for i,j,a,*_ in U])
    J=np.vstack([np.tile(p[j],(len(a),1)) for i,j,a,*_ in U])
    def vol(z):
        # Replace odd speed by i times itself, and divide odd output by i.
        c=I.T*np.cos(l*z)-J.T*np.cos(m*z)
        s=I.T*np.sin(l*z)-J.T*np.sin(m*z)
        return np.array([plus@c+minus@s,minus@c-plus@s])
    C0=vol(0)
    X=vol(r)
    N2=N@theta
    s=np.sum(w*N2**2)
    P=null_space(theta[None,:]).T@N.T
    def rows(t):
        nr=vol(t*r)
        return [np.vstack([d,np.zeros((3,len(w))) if j==0 else np.vstack([N2/np.sqrt(s),P]),a,b])
            for j,(d,a,b) in enumerate(zip(C0,X,nr))]
    def form(t,u,ce=1.,co=2.65,x=.25,pe=.70,po=.65,px=.68,proj=1,return_more=False):
        v=t/u;A=1-u*u;B=1-v*v
        G=r*r
        U=rows(t)
        K=0
        for Y,p,a,c in zip(U,(u,v),(A,B),(ce,co)):
            D=a*c+p*p*x-G*(p*p-t*t)*(1-proj*N2**2)
            if np.min(D)<=0:return 20+abs(np.min(D))
            Z=Y.copy();Z[11:19]*=p
            K=K+(Z*(w/D))@Z.T
        e=np.r_[np.full(2,pe*A),[z for j in range(3) for z in (0,0)]] # assign inverse Fourier pairs below
        V=A*pe*plus+B*po*minus
        H=np.eye(19)*px
        H[:8,:8]=(A*pe)**.5*plus+(B*po)**.5*minus
        H[8,8]=(co*B)**.5
        H[9:11,9:11]=np.eye(2)
        H[11:,11:]=np.eye(8)*px**.5
        active=[*range(9),*range(11,19)];con=[9,10,*range(19,27)]
        K=K[:19,:19]-K[:19,con]@np.linalg.solve(K[np.ix_(con,con)],K[con,:19])
        Z=(H@K@H)[np.ix_(active,active)]
        val,vec=np.linalg.eigh(Z)
        if return_more:return val[-4:],vec[:,-1],Z
        return val[-1]
    return form
if __name__=='__main__':
    from scipy.optimize import minimize_scalar
    for th in ([1,0,0],[1,1,1],[1,1,0],[1,.7,.4]):
        for q,x in [(.8,.13),(.88,.245),(.97,.366)]:
            f=setup(th,q)
            for proj in [1,0]:
                data=[]
                for t in np.arange(.1,1,.05):
                    a=minimize_scalar(lambda u:f(t,u,ce=1.,co=2.65,x=x,pe=.67,po=.65,px=.67,proj=proj),bounds=(t,1),method='bounded')
                    data.append([a.fun,t,a.x])
                print('weights',th,q,x,proj,np.round(max(data),5),flush=True)

