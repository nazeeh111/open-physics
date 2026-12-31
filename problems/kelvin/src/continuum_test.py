"""Numerical scouting for a sign proof in the continuum comparison, using skeleton condensation."""
import sys,time
from pathlib import Path
sys.path.insert(0,str(Path('proofs').resolve()))
from sector import *
import numpy as np,scipy.linalg as la,scipy.sparse as sp
def core(rows,lam):
    response=[]
    for M in entries(rows,Q(str(lam))):
        A=np.zeros((1241,1241))
        for (i,j),x in M.items():A[i,j]=A[j,i]=float(x)
        E=np.r_[0:80,1240]
        R=A[80:1240,E]
        F=la.cho_factor(A[80:1240,80:1240])
        S=A[np.ix_(E,E)]-R.T@la.cho_solve(F,R)
        response.append((S+S.T)*.5)
        print('core',min(abs(F[0].diagonal())),S[-1,-1],min(la.eigvalsh(S[:-1,:-1])),flush=True)
    return np.array(response)
def top(resp,S,E,q,c,penalty):
    n,t,P=reflection(S,E,q,c)
    U=np.zeros((n*20+len(t),)*2)
    for f,A,B in P:
        k=[];l=[];w=[]
        for i,row in enumerate(A):
            for j,v,rev in row:
                k.extend(range(i*20,i*20+20));l.extend(range(j*20,j*20+20)[::-1 if rev else 1]);w.extend([v]*20)
        for j,v in B:k.append(80);l.append(n*20+j);w.append(v)
        if k:np.add.at(U,(np.array(l)[:,None],l),resp[f][np.ix_(k,k)]*np.outer(w,w))
    if t:
        H=U[20*n:,:20*n]
        A=U[:20*n,:20*n]+H.T@la.solve(np.diag(t)/penalty-U[20*n:,20*n:],H)
    else:A=U
    return A
def run(lam=.15,penalty=2.,only=0,improve=0):
    t0=time.time()
    d=src();rows,V=reconstruct(d,improve=bool(improve));S,E=geometry(d)
    key='.scratch/resp_%g_%g.npy'%(lam,improve)
    if Path(key).exists():resp=np.load(key)
    else:
        resp=core(rows,lam);np.save(key,resp)
    for q in [(1,0,0),(1,1,0),(1,1,1),(0,0,0)][:int(only) or None]:
        smallest=[]
        for k,v in enumerate(flips):
            a=top(resp,S,E,q,v,penalty)
            spec=la.eigvalsh(a,subset_by_index=[0,4])
            smallest.append(float(spec[0]))
            print(''.join(map(str,q)),''.join(map(str,v)),len(a),np.round(spec[:4],8),flush=True)
        print('SUMMARY',lam,penalty,q,np.min(smallest),np.sum(np.array(smallest)<0),'elapsed',time.time()-t0,flush=True)
if __name__=='__main__':run(*map(float,sys.argv[1:]))
