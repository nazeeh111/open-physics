"""Study a robust flux bound from a fixed real projection, without a numerical eigenvector ansatz."""
from flux_test import *
from scipy.optimize import minimize_scalar
def fixed(th,q=.83,n=1,method=1):
    v=np.array(th,dtype=float);v/=np.linalg.norm(v)
    R=np.pi/2*q
    U=mesh(n)
    p=np.eye(8)
    I=np.vstack([np.tile(p[i],(len(a),1)) for i,j,a,*_ in U])
    J=np.vstack([np.tile(p[j],(len(a),1)) for i,j,a,*_ in U])
    N=np.vstack([c[-2] for c in U]);w=np.hstack([c[-1] for c in U])
    W=np.vstack([(a-b)/np.linalg.norm((a-b)[0]) for i,j,a,b,N,w in U])
    r1=np.hstack([a@v for i,j,a,b,N,w in U]);r2=np.hstack([b@v for i,j,a,b,N,w in U])
    z=np.abs(W@v)
    ty=np.hstack([np.full(len(a),0 if i<2 or j<2 else 2 if np.linalg.norm(a[0]-b[0])<1.05 else 1) for i,j,a,b,N,w in U])
    h=np.array([.111,.176,0.])[ty]
    if method==1:
        Z=(np.maximum(0,z-h*np.sqrt(np.maximum(0,1-z*z)))**2)/(1+h*h)
    elif method==2:Z=z**2
    elif method==3:Z=np.zeros_like(z)
    elif method==4:Z=np.maximum(0,z*z-h)
    else:Z=(N@v)**2
    G=R**2
    # Rows with even / odd output at zero and at R
    U=p[[0,1,3,2,5,4,7,6]]
    even=null_space(p-U).T
    odd=null_space(p+U).T
    if method==5:even=odd=p
    L=even.shape[0]
    pts=[even,odd,even,odd]
    H=[(a@I.T,a@J.T) for a in pts]
    def parts(h):
        return [(P*np.cos(h*r1)-Q*np.cos(h*r2),P*np.sin(h*r1)-Q*np.sin(h*r2)) for P,Q in H[:2]]
    X,Y=parts(R);B,D=parts(0)
    def initial(t):
        e,o=parts(R*t)
        def func(u,ce=1.,co=2.6,x=.22,pe=.67,po=.65,px=.55,cp=.012,cq=.07,centering=0,report=0,variable=None):
            v=t/u;j=1-u*u;k=1-v*v
            b0=j*ce+u*u*x-G*(u*u-t*t);b1=k*co+v*v*x-G*(v*v-t*t)
            if variable is None:
                A0=b0+G*(u*u-t*t)*Z-k*co*(cp+cq*(R*t)**2)
                A1=b1+G*(v*v-t*t)*Z-k*co*(cp+cq*(R*t)**2)
            else:
                A0=b0+G*(u*u-t*t)*Z-k*co*variable[0]
                A1=b1+G*(v*v-t*t)*Z-k*co*variable[1]
            if min(A0.min(),A1.min())<=0:return 20-min(A0.min(),A1.min())
            ae=1-centering*G*t*t;ao=1-centering*G*t*t
            d=u-centering*G*(1-t*t)*u
            h=v-centering*G*(1-t*t)*v
            g=np.sqrt(pe*j);gg=np.sqrt(po*k);z=np.sqrt(px)
            A=np.vstack([g*(B[0]-ae*e[0]),gg*(-ao*o[1]),z*(u*X[0]-d*e[0]),z*(u*Y[1]-h*o[1])])
            F=np.vstack([g*(ae*e[1]),gg*(D[0]-ao*o[0]),z*(d*e[1]-v*X[1]),z*(v*Y[0]-h*o[0])])
            W=(A*(w/A0))@A.T+(F*(w/A1))@F.T
            vals,vec=np.linalg.eigh(W)
            if report:return vals,vec[:,-1],W,[b0,b1],A0.min(),A1.min()
            return vals[-1]
        return func
    return initial
def test():
    for th in [[1,0,0],[1,1,1],[1,.5,.1],[1,1,0]]:
        for method in [1,3]:
            for q,x in [(.80,.115),(.86,.19)]:
                f=fixed(th,q,1,method)
                def check(params):
                    data=[]
                    for t in np.arange(.3,.981,.05):
                        B=f(t)
                        a=minimize_scalar(lambda u:B(u,*params),bounds=(t,1),method='bounded')
                        data.append([a.fun,t,a.x])
                    return np.round(max(data),4)
                print('cost',th,method,q,check([.98,2.65,x,.67,.65,.57]),check([1.08,2.65,x,.60,.64,.47,.012,.07,.05]),flush=True)
if __name__=='__main__':test()

