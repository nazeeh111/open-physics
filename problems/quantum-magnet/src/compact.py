"""Full XYZ Davies comparison, exact projected channels and recovery.

A binary Pauli is packed as X bits followed by Z bits.  Terms use real
coefficients for violations and zero-cost spectator checks at readout.
"""
from pathlib import Path
import json,math
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.stats import poisson
from scipy.linalg import expm
from scipy.optimize import brentq
from scipy.special import expit
from thermal import ROOT,basis,code
from design import cube

def sp(a,b,n):
    mask=(1<<n)-1
    return ((((a&mask)&(b>>n))^((a>>n)&(b&mask))).bit_count()&1)

def expand(fam,x):
    acc=0
    for i,b in enumerate(fam):
        if x>>i&1:acc^=b
    return acc

def coordinate_map(rows):
    d={}
    for i,u in enumerate(rows):
        r=1<<i
        while u:
            j=u.bit_length()-1
            if j not in d:
                d[j]=u,r;break
            b,t=d[j];u^=b;r^=t
        assert u
    def coords(u):
        q=0
        while u:
            b,t=d[u.bit_length()-1];u^=b;q^=t
        return q
    return coords

def entries(name):
    if name=='bare':return 1,[],[],[],1,2
    if name in ('tetra','tetra_weak'):
        # IXXX, XIYY, YYIZ, ZZZI in order of sites 1..4.
        # Their product is +I. Each site sees X,Y,Z once.
        w=[1/3]*4
        if name=='tetra_weak': w[0]*=.95
        return 4,[0x0e,0xcd,0xb3,0x70],w,[],0x18,0xc0
    if name in ('balanced','pair','weakened'):
        n=4
        terms=[15,240,255]
        weights={'balanced':[1/3]*3,'pair':[.5,.5,0.],'weakened':[.95/3,1/3,1/3]}[name]
        return n,terms,weights,[5<<4],5,3<<4
    design=json.loads((ROOT/'runs'/'design.json').read_text())
    if name=='plane':
        sel=next(d['incident'] for d in design['rows'] if (d['f'],d['g'])==(3,5))
        c=cube(3,5); n=8
        def shrink(v):
            return (v&15)|((v>>8&15)<<4)
        # The second plane factors completely out of the chosen register.
        assert shrink(int(sel['lx'],16))==0xa9 and shrink(int(sel['lz'],16))==0xc9
        terms=[shrink(v) for v in c['X'][:4]]+[shrink(v)<<8 for v in c['Z'][:4]]
        return n,terms,[1/4]*8,[0x50<<8],0xa9,0xc9<<8
    if name=='haah':
        c=code('haah',2); n=c['n']
        sel=design['haah']
        terms=c['X']+[u<<n for u in c['Z']]
        flags=[int(x,16) for x in sel['extra_X']]+[int(z,16)<<n for z in sel['extra_Z']]
        return n,terms,[1/8]*len(terms),flags,int(sel['lx'],16),int(sel['lz'],16)<<n
    raise ValueError(name)

class Compact:
    def __init__(self,name,axes='XYZ'):
        self.name=name
        n,T,w,flags,x,z=entries(name)
        self.n=n;self.terms=T;self.w=w
        D=list(basis(T).values())+flags
        self.s=D; self.logical=(x,z)
        assert len(basis(D))==len(D)==n-1
        assert sp(x,z,n) and all(not sp(a,b,n) for a in D for b in D+[x,z])
        self.phys=[(a<<i)|(b<<(i+n)) for i in range(n) for k,a,b in [('X',1,0),('Y',1,1),('Z',0,1)] if k in axes]
        self.shifts=[self.label(q) for q in self.phys]
        assert len(basis(self.shifts))==n+1
        incident=[sum(h for a,h in zip(T,w) if ((a|(a>>n))>>i)&1) for i in range(n)]
        self.budget=max(incident)
        assert self.budget<=1+1e-12
        self.dim=1<<(n+1)
        labels=np.arange(self.dim,dtype=np.int32)
        coords=coordinate_map(D)
        # Pure-integer energy classes, scaled to total incident budget one.
        cost=np.zeros(self.dim,dtype=np.int32)
        unit={'tetra':3,'tetra_weak':60,'balanced':3,'weakened':60,'pair':2,'bare':1,'plane':4,'haah':8}[name]
        for a,h in zip(T,w):
            v=coords(a);assert expand(D,v)==a
            a_int=round(h*unit); assert abs(a_int/unit-h)<1e-12
            cost += np.bitwise_count((labels>>2)&v)%2*a_int
        self.energy=cost/unit
        self.attempts=len(self.phys)
        self.group(labels,cost)

    def label(self,q):
        x,z=self.logical
        return sum(sp(q,w,self.n)<<j for j,w in enumerate([z,x]+self.s))

    def group(self,labels,cost):
        """Equitable refinement with exact integer comparisons, no hash collisions."""
        neighbors=labels[:,None]^np.array(self.shifts,dtype=np.int32)
        _,g=np.unique(2*cost+(labels==0),return_inverse=True)
        g=g.astype(np.int32)
        while True:
            sig=np.empty((self.dim,1+len(self.phys)),dtype=np.int32)
            sig[:,0]=g
            sig[:,1:]=g[neighbors]
            sig[:,1:].sort(axis=1)
            void=sig.view(np.dtype((np.void,sig.dtype.itemsize*sig.shape[1]))).ravel()
            _,reps,new,sizes=np.unique(void,return_index=True,return_inverse=True,return_counts=True)
            if len(reps)==int(g.max())+1:
                # current coloring is equitable. Adopt the new one after checking relabeling.
                assert len(np.unique(g[reps]))==len(reps)
                break
            g=new.astype(np.int32)
        self.g=new
        self.sizes=sizes
        self.rep=reps
        assert sizes[new[0]]==1
        assert np.all(cost==cost[reps][new])
        self.src=np.repeat(np.arange(len(reps)),self.attempts)
        self.dst=new[neighbors[reps]].ravel()
        self.delta=self.energy[reps][self.dst]-self.energy[reps][self.src]
        self.zero=np.zeros(len(reps));self.zero[new[0]]=1.

    def operator(self,beta):
        a=expit(-beta*self.delta)/self.attempts
        k=len(self.rep)
        ids=np.arange(k)
        stay=1-np.bincount(self.src,weights=a,minlength=k)
        M=csr_matrix((np.r_[a,stay],(np.r_[self.dst,ids],np.r_[self.src,ids])),shape=(k,k))
        w=self.sizes*np.exp(-beta*self.energy[self.rep])
        assert np.max(abs(M@w-w))<2e-10
        assert min(stay)>-1e-13
        return M
    def prob(self,p):
        v=p[self.g]/self.sizes[self.g]
        assert abs(v.sum()-1)<1e-8
        return v/v.sum()
    def solve(self,beta,times):
        M=self.operator(beta)
        if M.shape[0]<=128:
            G=(M.toarray()-np.eye(len(self.rep)))*self.attempts
            return np.array([self.prob(expm(G*t)@self.zero) for t in times])
        # Poisson uniformization. Normalize PMFs to suppress roundoff at large means.
        mu=self.attempts*np.asarray(times)
        K=int(poisson.isf(1e-13,max(mu)))
        W=poisson.pmf(np.arange(K+1)[:,None],mu[None,:])
        assert poisson.sf(K,max(mu))<=2e-13
        assert np.max(abs(W.sum(axis=0)-1))<1e-9
        W/=W.sum(axis=0)
        out=np.zeros((len(times),len(self.rep)))
        p=self.zero
        for j in range(K+1):
            for i in np.flatnonzero(W[j]):out[i]+=W[j,i]*p
            if j!=K:p=M@p
        return np.array([self.prob(row) for row in out])

    def best(self,beta,times):
        joint=self.solve(beta,times).reshape(len(times),-1,4)
        return joint.max(axis=2).sum(axis=1)

def main():
    names=['bare','balanced','pair','weakened','tetra','tetra_weak','plane','haah']
    times=[0,.05,.1,.25,.5,1,2,5,10,20,40]
    data={'axes':'XYZ','times':times,'curves':[]}
    for name in names:
        sys=Compact(name)
        info=dict(name=name,n=sys.n,budget=sys.budget,states=sys.dim,classes=len(sys.rep),
                  syndrome=[hex(u) for u in sys.s],logical=[hex(u) for u in sys.logical],
                  scans=[])
        print(name,sys.n,len(sys.rep),flush=True)
        for b in ([0] if name=='bare' else [0,4,8,12,16,20]):
            f=sys.best(b,times)
            assert np.max(np.diff(f))<2e-9
            if name=='bare':assert np.max(abs(f-(1+3*np.exp(-2*np.array(times)))/4))<1e-12
            info['scans'].append(dict(betaJ=b,Fe=f.tolist()))
            if b==16:
                if sys.n<=8:
                    info['t90']=brentq(lambda t:sys.best(b,[t])[0]-.9,0,5000.)
                if name in ('balanced','pair','tetra','tetra_weak'):
                    pr=sys.solve(b,[40])[0].reshape(-1,4)
                    info['joint_at40']=pr.tolist();info['ML_table']=pr.argmax(axis=1).tolist()
                    if name in ('balanced','tetra'):
                        info['no_jump_40']=math.exp(-12*40*expit(-b*2/3))
                        assert pr.max(axis=1).sum()>=info['no_jump_40']
                print('Fe(40)',f[-1], 't90',info.get('t90'),flush=True)
        if name in ['balanced','pair','plane','weakened','tetra','tetra_weak','haah']:
            # Bracket a crossing, not an assertion of a unique physical transition.
            info['beta90']=brentq(lambda b:sys.best(b,[40])[0]-.9,6.,26.)
        if name=='haah':
            info['t90']=brentq(lambda t:sys.best(16,[t])[0]-.9,10.,40.,xtol=2e-7)
        if name in ['haah','plane']:
            old=Compact(name,'XZ')
            info['XZ_control']=old.best(16,[40])[0]
            expct={'plane':.9243193996127888,'haah':.8670389211243914}[name]
            assert abs(info['XZ_control']-expct)<1e-9
        data['curves'].append(info)
    (ROOT/'runs'/'compact.json').write_text(json.dumps(data,indent=2)+'\n')

if __name__=='__main__':main()
