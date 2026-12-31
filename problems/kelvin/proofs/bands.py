"""Extend the phase comparison to neighborhoods in continuous Bloch space."""
from double import *
import comparison
reserve=Q(3,25)
penalty=Q(13,20)
def revised(D):return comparison.reconstruct(D,improve=True,reserve=reserve)
def estimate(D,lam,rad):
    # rad is reduced frequency. Physical shift norm is at most rad*pi/2.
    h=rad*Q(11,7)
    j,g,eg,em=[Q(D['bridge'][k]) for k in ['j','G_relative','eps_grad','eps_mass']]
    assert (reserve-eg)/(1+g)>Q(119,1000)
    assert Q(95,1000)**2>Q(9,1000) and Q(10,3)**2>11
    K=Q(4,10000)
    tau=Q(3,25)
    f=penalty*(1+1/tau)*11*K
    assert 0<f<1
    assert Q(354,100)**2>12*Q(102,100)**2*(1+j)
    d=penalty*(1+tau)*((1+j)*Q(95,1000)+j*Q(10,3)+Q(354,100)*h)**2
    a=lam/(1+lam*K/(1-f))-d-em
    assert a>0
    return a/(1+j)-(Q(1000,119)-1)*h*h
def run_extended(exe):
    D=src()
    rows,V=revised(D)
    S,E=geometry(D)
    G,W=volumes(S,V)
    assert G<11 and W<Q(9,1000)
    for j in range(8):
        assert (1+Q(D["bridge"]["j"]))*sum(3*sum(x[2] for x in rows[f]) for f,pair,_ in S.values() if j in pair)<6
    for q,lam,radius in [((1,0,0),21,54),((1,1,0),60,103),((1,1,1),105,142),((0,0,0),130,160)]:
        lam=Q(lam,100);r=Q(radius,1000)
        lower=estimate(D,lam,r)
        assert lower>0,(q,float(lower))
        R=reduce_core(exe,rows,lam)
        losses=[]
        for v in flips:
            A,n,g=assemble(R,S,E,q,v)
            # Replace the auxiliary block -I/2 by -I/penalty. Round further downward.
            _,sizes,_=reflection(S,E,q,v)
            for i,b in enumerate(sizes):A[n+i,n+i]+=(b*ONE*(Q(1,PEN)-1/penalty))//1
            neg,lo,work,_=run_engine(exe,n+g,0,A)
            assert neg>=g
            losses.append(neg-g)
        count=sum(losses)
        print('phase',''.join(map(str,q)),'shift',lam,'excluded dimensions',losses,'radius',r,
              'margin at center / at radius in millionths',estimate(D,lam,Q())*10**6//1,lower*10**6//1,flush=True)
        assert count==(0 if any(q) else 3)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    handle,name=tempfile.mkstemp(dir=BASE,prefix='.band-pivots-')
    os.close(handle)
    exe=Path(name)
    try:build(exe);run_extended(exe)
    finally:exe.unlink(missing_ok=True)
