"""Single-chamber flux projection experiment. Compare to the full stacked Gram."""
from flux_test import *
from scipy.optimize import minimize_scalar
def local(th,q=.85,n=1,method=0):
    v=np.array(th,dtype=float);v/=np.linalg.norm(v)
    R=np.pi/2*q
    chambers=[]
    for data in mesh(n):
        i,j,P,Q,N,w=data
        for c,l in [(i,P),(j,Q)]:
            if c in (0,1,2,4,6):
                while c>=len(chambers):chambers.append([])
                chambers[c].append((l@v,w,(N@v)**2))
    tups=[np.concatenate(a,axis=1) for a in chambers if a]
    x,w,Z=np.stack(tups,axis=1) if False else (0,0,0)
    L=max(a.shape[1] for a in tups)
    z,a,zz=np.pad(tups[0],((0,0),(0,L-tups[0].shape[1])))
    z,a,zz=np.stack([np.pad(t,((0,0),(0,L-t.shape[1]))) for t in tups],axis=1)
    if method:
        zz=np.maximum(0,np.sqrt(zz)-method)**2
    C=np.cos(R*z);S=np.sin(R*z)
    def eval(t,u,ce=1.,co=2.65,x=.2,pe=.67,po=.65,px=.67,proj=1,cp=.02,cq=.06,detail=False):
        v=t/u;j=1-u*u;k=1-v*v
        D=np.array([j*ce+u*u*x-(u*u-t*t)*R**2*(1-proj*zz),k*co+v*v*x-(v*v-t*t)*R**2*(1-proj*zz)])
        D-=k*co*(cp+cq*(R*t)**2)
        if D.min()<=0:return 20-D.min()
        c=np.cos(R*t*z);s=np.sin(R*t*z)
        e=np.zeros_like(c)
        M=0
        for l,m in enumerate([[c,s,c*0+np.sqrt(j*pe),e,np.sqrt(px)*u*C,np.sqrt(px)*u*S],[-s,c,e,c*0+np.sqrt(k*po),-np.sqrt(px)*v*S,np.sqrt(px)*v*C]]):
            Y=np.stack(m,axis=1)
            M=M+(Y*(2*a/D[l])[:,None,:])@Y.transpose(0,2,1)
        Z=M[:,2:,2:]-M[:,2:,:2]@np.linalg.solve(M[:,:2,:2],M[:,:2,2:])
        if detail:return np.linalg.eigvalsh(Z),D.min(axis=2)
        return np.linalg.eigvalsh(Z).max()
    return eval
def test():
    for th in [[1,0,0],[1,1,1],[1,.5,.1]]:
        for method in [0,.17]:
            for q,x in [(.8,.13),(.85,.17),(.88,.22),(.94,.32)]:
                f=local(th,q,2,method)
                def check(params):
                    data=[]
                    for t in np.arange(.3,.981,.04):
                        a=minimize_scalar(lambda u:f(t,u,*params),bounds=(t,1),method='bounded')
                        data.append([a.fun,t,a.x])
                    return np.round(max(data),4)
                print('cost',th,method,q,check([1.,2.65,x,.67,.65,.65]),check([1.12,2.63,x,.6,.65,.5]),flush=True)
if __name__=='__main__':test()

