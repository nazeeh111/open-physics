"""Numerical enclosure design. Use matrix entries retaining all chamber signs."""
from flux_test import *
from scipy.optimize import minimize_scalar
from math import factorial
def upper(th,q=.90,power=4,scale=1,weight=1):
    v=np.array(th,dtype=float);v/=np.linalg.norm(v)
    R=np.pi/2*q
    H=mesh(1)
    I=np.eye(8)[[i for i,*_ in H]]
    J=np.eye(8)[[j for i,j,*_ in H]]
    N=np.array([(a-b)[0]/np.linalg.norm((a-b)[0]) for i,j,a,b,n,w in H])
    lens=np.array([np.linalg.norm((a-b)[0]) for i,j,a,b,n,w in H])
    ty=np.array([0 if i<2 or j<2 else 2 if l<1.05 else 1 for l,(i,j,*_) in zip(lens,H)])
    # Use a center displaced in the projected plane by the polygon average.
    cen=np.array([w@((a+b)/2)/w.sum() for i,j,a,b,n,w in H])
    cen-=((cen*N).sum(1)[:,None])*N
    cen+=np.array([.014,0.,0.])[ty,None]*N
    alpha=N@v
    h=alpha*lens/2
    y=cen@v
    l=y+h;m=y-h
    z=np.abs(alpha)
    d=np.array([.111,.176,0.])[ty]
    Z=np.maximum(0,z-d*np.sqrt(np.maximum(0,1-z*z)))**2/(1+d*d)*weight
    P=np.eye(8)
    inv=P[[0,1,3,2,5,4,7,6]]
    U=null_space(P-inv).T
    V=null_space(P+inv).T
    L=U.shape[0]
    blocks=[(B@I.T,B@J.T) for B in (U,V)]
    area=np.array([.43802,.30524,.55261])[ty]
    # per-face Hankel upper bounds for the averaged evaluation vectors.
    H1=np.array([.034,.020,0.])[ty]*scale
    H2=np.array([.049,.035,.066])[ty]*scale
    H3=np.array([.446,.382,.501])[ty]
    def envelope():
        coef=np.zeros((power+1,power+1,len(ty)))
        coef[0,0]=1
        for i in range(power+1):
            for j in range(i,power+1):
                k=i+j
                if k==0:continue
                value=H1 if k==1 else H2*H3**(k-2)
                if i==j:coef[i,i]+=value
                else:
                    if k%2==0:
                        value=value*.5
                        coef[i,j]=coef[j,i]=value
                    xi=[1.,2.7,.72,.65,.19,.07,.02,.01]
                    r=xi[j]/xi[i]
                    coef[i,i]+=r*value;coef[j,j]+=value/r
        return coef
    W=envelope()
    W=W.transpose(2,0,1)
    def parts(r):
        V=np.array([(1j*r)**k/factorial(k) for k in range(power+1)])
        Z=V[None,:]*np.exp(1j*r*l[:,None]);Y=V[None,:]*np.exp(1j*r*m[:,None])
        lines=[]
        for P,Q in blocks:
            H=P[:,:,None]*Z-Q[:,:,None]*Y
            lines.append((H.real,H.imag))
        return lines
    X,Y=parts(R);B,D=parts(0)
    def initial(t):
        e,o=parts(R*t)
        def fun(u,ce=1.04,co=2.65,x=.21,pe=.55,po=.70,px=.58,cp=.01,cq=.079,centering=.05,report=0):
            v=t/u;j=1-u*u;k=1-v*v;G=R**2
            b0=j*ce+u*u*x-G*(u*u-t*t);b1=k*co+v*v*x-G*(v*v-t*t)
            A0=b0+G*(u*u-t*t)*Z-k*co*(cp+cq*(R*t)**2)
            A1=b1+G*(v*v-t*t)*Z-k*co*(cp+cq*(R*t)**2)
            if min(A0.min(),A1.min())<=0:return 20-min(A0.min(),A1.min())
            ae=1-centering*G*t*t;ao=1-centering*G*t*t
            d=u-centering*G*(1-t*t)*u
            h=v-centering*G*(1-t*t)*v
            g=np.sqrt(pe*j);gg=np.sqrt(po*k);z=np.sqrt(px)
            A=np.vstack([g*(B[0]-ae*e[0]),gg*(-ao*o[1]),z*(u*X[0]-d*e[0]),z*(u*Y[1]-h*o[1])])
            F=np.vstack([g*(ae*e[1]),gg*(D[0]-ao*o[0]),z*(d*e[1]-v*X[1]),z*(v*Y[0]-h*o[0])])
            def compute(L,h):
                a=(L.transpose(1,0,2)@W).transpose(1,0,2)
                return (a*(area/h)[None,:,None]).reshape((16,-1))@L.reshape((16,-1)).T
            C=compute(A,A0)+compute(F,A1)
            lam,vec=np.linalg.eigh(C)
            if report:return lam,vec[:,-1],C,(A0.min(),A1.min())
            return lam[-1]
        return fun
    return initial
if __name__=='__main__':
    for th in [[1,0,0],[1,1,1],[1,.5,.1],[1,1,0]]:
        for scale in [1.0]:
            f=upper(th,scale=scale)
            for c in [0,.035,.08,-.05]:
                L=[]
                for t in np.arange(.3,.981,.05):
                    B=f(t)
                    a=minimize_scalar(lambda u:B(u,centering=c),bounds=(t,1),method='bounded')
                    L.append([a.fun,t,a.x])
                print('cost',th,scale,c,np.round(max(L),4),flush=True)

