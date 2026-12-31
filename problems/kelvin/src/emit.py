"""Export eight representative triangular fans as integer Bernstein control nets."""
import numpy as np
from film import *
import json,sys
def tag(f,k):
    g,l=f.macros[k]
    i,j,t,vs=f.faces[g]
    c=cell(i)
    n=next(a for a in range(len(c.indices)) if c.indices[a]==j and np.array_equal(c.shifts[a],t))
    def three(m):
        z=c.triples[c.faces[n-1][m%len(vs)]]
        return sorted([[0,0,0]]+[list(map(int,c.offsets[a]*2)) for a in z])
    assert i<2 or j>=2
    return [list(map(int,S[i]*2)),list(map(int,c.offsets[n]*2)),three(l),three(l+1)]
def data(f,X,path):
    p=f.p; n=f.n
    q=10**12
    out=[]
    for k in f.reps:
        a=tag(f,k)
        shift=np.array(a[0])/2
        P=lag_inv(p)@(X[k*n*n:(k+1)*n*n]-shift)
        T={}
        for rows,Y in zip(f.barys,P):
            for u,y in zip(rows,Y):
                z=np.rint(y*q).astype(np.int64)
                key=tuple(u)
                if key in T: assert np.max(abs(T[key]-z))<=2
                T[key]=z
        out.append([a,[list(map(int,T[k])) for k in triples(n*p)]])
    with open(path,'w') as g:json.dump(dict(degree=p,subdivisions=n,scale=q,fans=out),g,separators=(',',':'))
if __name__=='__main__':
    p,n=map(int,sys.argv[1:3])
    y=np.load('.scratch/film_%d_%d.npz'%(p,n))
    f=Foam(p,n)
    assert abs(f.lifted(y['x'])-y['X']).max()<1e-12
    data(f,y['X'],sys.argv[3])
