"""Coincidence rotations of dense layers, including vacancy and interstitial starts."""
import itertools,json,sys
from pathlib import Path
import numpy as np
from perturb import canonical,assess

L=np.array([[4.,2.],[-2.,4.]])
Q=np.array([[0.,1.],[-1.,0.]])
ROT=np.array([[3.,4.],[-4.,3.]])/5
DENSE=np.array([[0.,1.],[1.,.5],[1.,-.5]])
HOLES=np.array([[2*k,0.] for k in range(5)])

def torus(d):
    v=d@np.linalg.inv(L)
    return (v-np.rint(v))@L

def arrangements(A,B):
    """Order perfect matches by the total squared separation of paired holes."""
    delta=torus(B[None]-A[:,None])
    assert delta.shape==(5,5,2)
    keys=set()
    for _,p in sorted((sum(delta[i,j]@delta[i,j] for i,j in enumerate(p)),p)
                      for p in itertools.permutations(range(5))):
        step=delta[np.arange(5),p]
        mid=canonical(A+step/2,L)
        key=tuple(sorted(tuple(y) for y in np.rint(mid*1e6).astype(int)))
        if key in keys:continue
        keys.add(key)
        yield mid,np.linalg.norm(step,axis=1)

def dense(H,R):
    return canonical((H[:,None,:]+DENSE@R).reshape(-1,2),L)

def largest_hole(D0,D1,mid):
    F=np.array(list(np.ndindex(48,48)))/48
    P=np.vstack((D0,D1,mid))
    d=torus(F[:,None,:]@L-P[None])
    gap=np.sum(d*d,axis=2)
    gap[:,:len(D0)+len(D1)]+=.25
    return (F@L)[np.argmax(gap.min(axis=1))]

def build(turn,j,k,mode):
    # The coincidence basis rows have length sqrt(20). Every oriented
    # dense layer admits the same two periods.
    R=ROT if turn==0 else ROT@Q
    assert np.max(abs(L@R.T/2-np.rint(L@R.T/2)))<1e-10
    shift=np.array([j,k])@L/20
    A=canonical(HOLES,L)
    B=canonical(HOLES@R+shift,L)
    D0,D1=dense(A,np.eye(2)),dense(B,R)
    choices=arrangements(A,B)
    M,p=next(choices)
    S=M
    if mode=='vacancy':S=np.delete(M,int(np.argmax(p)),axis=0)
    if mode=='interstitial':S=np.vstack((M,largest_hole(D0,D1,M)))
    if mode=='swap':S=next(choices)[0]
    if mode=='split':M=S=np.delete(M,int(np.argmax(p)),axis=0)
    layer=[D0,M,D1,S]
    X=np.vstack([np.column_stack((P,np.full(len(P),i*.5))) for i,P in enumerate(layer)])
    T=np.eye(3);T[:2,:2]=L;T[2,2]=2.
    # Match mean volume by a transverse contraction or dilation.
    a=np.sqrt(len(X)/40)
    metric=np.diag((a,a,1.))
    return canonical(X@metric,T@metric),T@metric

def run(path):
    out=Path(path)
    with out.open('x') as f:
        for turn in (0,1):
            for j,k in ((0,0),(1,0),(2,0),(0,2),(2,2),(1,1)):
                for mode in ('match','swap','vacancy','interstitial','split'):
                    label=f'twist-{turn}-{j}{k}-{mode}'
                    X,T=build(turn,j,k,mode)
                    r=assess(X,T,label)
                    print(label,len(X),r['history'][0],r['flat'],flush=True)
                    f.write(json.dumps(r,separators=(',',':'),allow_nan=False)+'\n');f.flush()
if __name__=='__main__':run(sys.argv[1])
