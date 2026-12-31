"""Scout all reflection parities after reserving part of the Dirichlet energy."""
from continuum_test import *
def run_(etaout,lamout,weights):
    D=src()
    S,E=geometry(D)
    for eta in etaout:
        rows,V=reconstruct(D,improve=True,reserve=Q(str(eta)))
        for q,lam in zip([(1,0,0),(1,1,0),(1,1,1),(0,0,0)],lamout):
            prof=core(rows,lam)
            for wt in weights:
                vals=[]
                for c in flips:
                    a=top(prof,S,E,q,c,wt)
                    shift=1 if q==(0,0,0) and sum(c)==1 else 0
                    vals.append(la.eigvalsh(a,subset_by_index=(shift,shift))[0])
                print('TEST',q,'lam',lam,'reserve',eta,'price',wt,'worst',float(min(vals)),list(map(float,np.round(vals,6))),flush=True)
if __name__=='__main__':run_([.12],[.21,.60,1.05,1.3],[.65,2.0])
