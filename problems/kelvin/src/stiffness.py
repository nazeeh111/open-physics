"""Numerical search for lower bounds optimized for each parity at primitive and doubled phases."""
from continuum_test import *
D=src();S,E=geometry(D)
def prepare(D,grad):
    rows,V=reconstruct(D,improve=True,reserve=Q(str(grad)))
    M=[]
    for m in [Q(0),Q(1)]:
        arr=[]
        for H in entries(rows,m):
            mat=np.zeros((1241,1241))
            for (i,j),x in H.items():mat[i,j]=mat[j,i]=float(x)
            arr.append(mat)
        M.append(arr)
    h=np.array(M[0])
    return h,np.diagonal(h-np.array(M[1]),axis1=1,axis2=2)
def trace(L,s):
    K,M=L;Z=[]
    for h,m in zip(K,M):
        A=h-np.diag(s*m)
        d=np.r_[0:80,1240];I=np.s_[80:1240]
        B=A[I,d];Q=la.cho_factor(A[I,I]);F=A[np.ix_(d,d)]-B.T@la.cho_solve(Q,B)
        Z.append((F+F.T)*.5)
    return Z
def find(Q,U,q,chs,P):
    lo=0;hi=4.5
    for j in range(10):
        t=(lo+hi)*.5
        R=trace(U,t);keep=True
        for i in chs:
            a=top(R,S,E,q,flips[i],P)
            try:
                if not any(q) and sum(flips[i])==1:keep=la.eigvalsh(a,subset_by_index=(1,1))[0]>0
                else:la.cholesky(a,overwrite_a=True,check_finite=False)
            except la.LinAlgError:keep=False
            if not keep:break
        if keep:lo=t
        else:hi=t
    print('threshold',Q,q,chs,P,lo,hi,flush=True)
if __name__=='__main__':
    for eta in [0,.46,.52]:
        H=prepare(D,eta)
        if not eta:
            for g in [.35,.5]:
                find(eta,H,(1,0,0),[1,2],g)
                find(eta,H,(0,0,0),[1],g)
        else:
            find(eta,H,(0,0,0),[3],1.)
            find(eta,H,(0,0,0),[0],.5)
