"""Reserve both a mass and gradient term on the periodic space modulo translations."""
from double import *
def run_acoustic(exe):
    D=src();S,E=geometry(D)
    reserve=Q(565,1000)
    rows,V=reconstruct(D,improve=True,reserve=reserve)
    G,W=volumes(S,V)
    assert G<11 and W<Q(9,1000)
    for j in range(8):
        assert (1+Q(D["bridge"]["j"]))*sum(3*sum(x[2] for x in rows[f]) for f,pair,_ in S.values() if j in pair)<6
    shift=Q(57,100);P=Q(1,2);q=flips[0]
    R=reduce_core(exe,rows,shift)
    total=0
    for chi in flips:
        A,n,g=assemble(R,S,E,q,chi)
        _,sizes,_=reflection(S,E,q,chi)
        for i,b in enumerate(sizes):A[n+i,n+i]+=(b*ONE*(Q(1,PEN)-1/P))//1
        neg,lo,work,_=run_engine(exe,n+g,0,A)
        print('reflection',chi,'auxiliary',g,'negative',neg,'pivot',lo,flush=True)
        assert neg-g==int(sum(chi)==1)
        total+=neg-g
    assert total==3
    j,gd,eg,em=[Q(D['bridge'][k]) for k in ['j','G_relative','eps_grad','eps_mass']]
    assert (reserve-eg)/(1+gd)>Q(564,1000)
    assert Q(95,1000)**2>W and Q(10,3)**2>G
    K=Q(1,1000);f=P*4*K*11
    d=4*P*((1+j)*Q(95,1000)+j*Q(10,3))**2
    m=(shift/(1+shift*K/(1-f))-d-em)/(1+j)
    print('mass after loss in millionths',10**6*m//1,'gradient > .564',flush=True)
    assert m>Q(549,1000)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    handle,name=tempfile.mkstemp(dir=BASE,prefix='.shear-pivots-')
    os.close(handle)
    try:build(Path(name));run_acoustic(Path(name))
    finally:Path(name).unlink(missing_ok=True)
