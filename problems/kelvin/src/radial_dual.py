"""Explore a two-parameter flux correction to the radial coverage estimate.
The finite LP samples directions. It is not a certificate.
"""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
import sys,json
from pathlib import Path

def solve(h=.616,steps=20,ca=.29,cb=.23,style='ab'):
    j=np.arange(4*steps+1);r=j/steps
    n=r.size
    # Use the field a[(1+w)e-2 mu y] + b(1-w)e.
    mu=np.linspace(-1,1,101)[:,None]
    w=mu**2+(1-mu**2)*np.linspace(0,1,13)[None,:]
    # Include samples at s=2 by adding the two limiting feasible mu.
    R=(r[:-1,None,None]+r[1:,None,None])/2
    s=np.sqrt(np.maximum(0,R*R+w-2*R*mu))
    d=np.abs(s-2)
    loss=1000*np.maximum(0,h-d)**2*(h+2*d)/(24*np.maximum(s,.001))
    ua=-steps*(1+w-2*mu**2)
    va=6*mu-2*(1+mu**2)/R
    ub=-steps*(1-w)
    vb=2*mu-2*(1-w)/R
    matrix=np.stack(np.broadcast_arrays(va/2-ua,va/2+ua,vb/2-ub,vb/2+ub),axis=-1)
    matrix=matrix.reshape(n-1,-1,4);loss=loss.reshape(n-1,-1)
    chosen=[{int(np.argmax(cost)),0,len(cost)-1} for cost in loss]
    # n heights per coefficient, n-1 per cost, and envelope slots up to r=5.
    L=n-1+steps
    size=3*n-1+2*L
    coeff=np.zeros(size)
    coeff[2*n:3*n-1]=np.diff(r**3)
    for t,c in enumerate((ca,cb)):
        coeff[3*n-1+t*L:3*n-1+(t+1)*L]=np.diff((np.arange(L+1)/steps)**3)*c
    bd=[(0,0) if k in [0,n-1] or kind not in style else (-3.,3.) for kind in ['a','b'] for k in range(n)]
    bd+=[(-10,30)]*(n-1)+[(0,None)]*(2*L)
    S=[set([i]) for i in range(L)]
    for it in range(20):
        row=[];col=[];data=[];rhs=[]
        def constraint(cols,weights,z):
            row.extend([len(rhs)]*len(cols));col.extend(cols);data.extend(weights);rhs.append(z)
        for i,indices in enumerate(chosen):
            for k in sorted(indices):
                constraint([i,i+1,n+i,n+i+1,2*n+i],[*matrix[i,k],-1],-loss[i,k])
        for i in range(L):
            for t in range(2):
                for k in range(max(0,i-steps),min(n,i+steps+2)):
                    for sign in [-1,1]:
                        constraint([k+n*t,3*n-1+L*t+i],[sign,-1],0)
        A=coo_matrix((data,(row,col)),shape=(len(rhs),size)).tocsr()
        sol=linprog(coeff,A,b_ub=rhs,bounds=bd,method='highs')
        assert sol.success,sol.message
        z=sol.x
        heights=np.stack((z[:n-1],z[1:n],z[n:2*n-1],z[n+1:2*n]),axis=1)
        cost=loss+np.einsum('ijk,ik->ij',matrix,heights)
        excess=cost.max(axis=1)-z[2*n:3*n-1]
        print(it,sol.fun/1000,excess.max(),flush=True)
        if excess.max()<1e-6:break
        for i,idx in enumerate(chosen):idx.add(int(cost[i].argmax()))
    total=np.dot(coeff[2*n:3*n-1],cost.max(axis=1))/1000
    aa=np.dot(coeff[3*n-1:3*n-1+L],z[3*n-1:3*n-1+L])/ca/1000
    bb=np.dot(coeff[3*n-1+L:],z[3*n-1+L:])/cb/1000
    print('objective raw cost coeffA coeffB',total+ca*aa+cb*bb,total,aa,bb,flush=True)
    print('coefficients at every 4th node')
    for k in range(0,n,4):print(round(float(r[k]),3),*[round(float(x),6) for x in (z[k],z[n+k])])
    return dict(steps=steps,h=h,a=np.rint(z[:n]*1000000).astype(int).tolist(),b=np.rint(z[n:2*n]*1000000).astype(int).tolist())
if __name__=='__main__':
    s=solve(float(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),sys.argv[5])
    Path(sys.argv[6]).write_text(json.dumps(s)+'\n')
