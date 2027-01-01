"""Exploratory constraint generation for the angular coverage kernel.
Use only as a proposal. Uniform confirmation is a separate integer calculation.
"""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from pathlib import Path
import sys,json
def solve(h,steps,style='abcde',prices=(.32,.24,.26,.32,.24),ngrid=110,extent=4):
    n=steps*extent+1;L=n-1+steps
    grid=np.arange(n)/steps
    nnei=len(style)
    assert len(prices)==nnei
    # The unknowns are radial nodal values, local envelopes and expanded supports.
    m=np.linspace(-1,1,ngrid+1)[:,None]
    w=m*m+(1-m*m)*np.linspace(0,1,22)[None,:]
    r=(grid[1:,None,None]+grid[:-1,None,None])/2
    t=np.sqrt(np.maximum(0,r**2+w-2*r*m))
    z=abs(t-2)
    loss=1000*np.maximum(0,h-z)**2*(h+2*z)/(24*np.maximum(t,.001))
    basis={
      'a':(1+w-2*m*m,(2+2*m*m)/r-6*m),
      'b':(1-w,2*(1-w)/r-2*m),
      'c':(m*(1-m*m),2*m*(1-w+m*m)/r+1-5*m*m),
      'd':(m*(1-w),2*m*(1-w)/r+1-w-2*m*m),
      'e':(m*(1-w),3-5*w),
      'f':(m*m*(1-m*m),m*m*(2-3*w+3*m*m)/r+2*m-6*m**3),
      'g':(m*m*(1-w),2*m*m*(1-w)/r+2*m*(1-w)-2*m**3),
      'h':(m*m*(1-w),4*m-6*m*w),
    }
    H=[]
    for l in style:
        alpha,beta=basis[l]
        H.extend([steps*alpha-beta/2,-steps*alpha-beta/2])
    H=np.stack(np.broadcast_arrays(*H),axis=-1).reshape(n-1,-1,len(H))
    loss=loss.reshape(n-1,-1)
    chosen=[{int(np.argmax(cost)),0,len(cost)-1} for cost in loss]
    start=n*nnei
    base=start+n-1
    size=base+nnei*L
    coeff=np.zeros(size)
    coeff[start:base]=np.diff(grid**3)
    for l,price in enumerate(prices):coeff[base+L*l:base+L*(l+1)]=np.diff((np.arange(L+1)/steps)**3)*price
    bd=([(0,0)]+[(-2,2)]*(n-2)+[(0,0)])*nnei+[(0,None)]*(size-start)
    row=[];col=[];data=[];rhs=[]
    def constrain(items,r):
        for x,y in items:
            row.append(len(rhs));col.append(x);data.append(y)
        rhs.append(r)
    for i in range(L):
        for l in range(nnei):
            for k in range(max(0,i-steps),min(n,i+steps+2)):
                for sign in [-1,1]:
                    constrain([(k+n*l,sign),(base+l*L+i,-1)],0)
    bottom=len(rhs);off=len(row)
    for it in range(32):
        del row[off:];del col[off:];del data[off:];del rhs[bottom:]
        for i,idx in enumerate(chosen):
            cols=[n*j+i+k for j in range(nnei) for k in (0,1)]+[start+i]
            for u in sorted(idx):
                constrain(zip(cols,[*H[i,u],-1]),-loss[i,u])
        A=coo_matrix((data,(row,col)),shape=(len(rhs),size)).tocsr()
        sol=linprog(coeff,A,b_ub=rhs,bounds=bd,method='highs')
        assert sol.success,sol.message
        y=sol.x
        height=np.array([y[n*j+k:n*j+n-1+k] for j in range(nnei) for k in (0,1)]).T
        energy=loss+np.einsum('ijk,ik->ij',H,height)
        discrepancy=energy.max(axis=1)-y[start:base]
        print(it,sol.fun/1000,discrepancy.max(),flush=True)
        if discrepancy.max()<2e-7:break
        for j,s in enumerate(chosen):
            s.add(int(energy[j].argmax()))
    sat=np.maximum(0,energy.max(axis=1))
    raw=np.dot(coeff[start:base],sat)/1000
    sums=[float(np.dot(coeff[base+L*l:base+L*l+L],y[base+L*l:base+L*l+L])/price/1000) for l,price in enumerate(prices)]
    print('shell',h,style,steps,'total',raw+np.dot(prices,sums),'raw',raw,'weights',sums,flush=True)
    return dict(steps=steps,h=h,**{tag:np.rint(y[n*i:n*(i+1)]*10**6).astype(int).tolist() for i,tag in enumerate(("harmonic" if v=="h" else v) for v in style)})

if __name__=='__main__':
    shape=sys.argv[3]
    costs=dict(zip('abcdefgh',[.354,.214,.239,.315,.187,.44,.46,.44]))
    x=solve(float(sys.argv[1]),int(sys.argv[2]),shape,[costs[k] for k in shape])
    Path(sys.argv[4]).write_text(json.dumps(x)+'\n')
