"""Look for canceling lower-order forms supported on individual shared films."""
from waves import *
import scipy.linalg as la
def transfers(f,C,pr,base,penalty,delta,iters,path):
    T=[];R=[];D=[]
    for t,(i,j,h,vs) in enumerate(f.faces):
        K=np.concatenate([np.arange(f.offset[k],f.offset[k+1]) for k in sorted(f.facesets[t])])
        L=np.searchsorted(C[i].ind,K);U=np.searchsorted(C[j].ind,K)
        assert np.array_equal(C[i].ind[L],C[j].ind[U])
        Z=C[i].T[L]
        assert np.all(Z==C[j].T[U])
        P=np.eye(len(K))-Z@Z.T/len(vs)
        T.append((i,j,np.ix_(L,L),np.ix_(U,U),P))
        R.append(np.zeros_like(P));D.append(np.zeros_like(P))
    H=[y.h(pr,base,penalty)+y.T@y.T.T for y in C]
    for l in range(iters):
        A=[x.copy() for x in H]
        for (i,j,L,U,P),w in zip(T,R):
            A[i][L]+=w;A[j][U]-=w
        neg=[];energy=[];cost=0
        for a in A:
            # Only the negative subspace enters the distance to the shifted cone.
            e,Q=la.eigh(a,subset_by_index=(0,18),driver='evr')
            if e[-1]<delta:e,Q=la.eigh(a,driver='evd')
            k=sum(e<delta)
            energy.append(e[0])
            neg.append((Q[:,:k]*(delta-e[:k]))@Q[:,:k].T)
            cost+=np.sum((delta-e[:k])**2)
        if l%10==0 or min(energy)>delta/2:
            print('iteration',l,'worst',min(energy),'total residual',cost**.5,'max coeff',max(abs(r).max() for r in R),flush=True)
        if min(energy)>delta/2:break
        for t,(i,j,L,U,P) in enumerate(T):
            F=P@(neg[i][L]-neg[j][U])@P
            D[t]=min(l/(l+3),.95)*D[t]+.15*F
            R[t]+=D[t]
    if path:np.savez(path,*R,worst=min(energy),base=base,penalty=penalty)
    return min(energy)
if __name__=='__main__':
    for z in sys.argv[1:]:
        p,n=map(int,z.split(','))
        f,x,pr=load(p,n)
        C=chambers(f,x,pr,2*p+4)
        transfers(f,C,pr,1.7,1,.001,151,'.scratch/pair%d_%d.npz'%(p,n))
