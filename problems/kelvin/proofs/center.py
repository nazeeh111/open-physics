"""The two additional zero-phase estimates for the whole radial interpolation."""
from axis import *
def run_center(exe):
    D=src();S,E=geometry(D);q=flips[0]
    for reserve,ids,shift,pressure,price,charge,goal in [
        (520000,[0],1460,500,550,55,1390),
        (20,[1,2,4],2775,650,700,102,2650)]:
        rows,V=reconstruct(D,improve=True,reserve=Q(reserve,10**6))
        G,W=volumes(S,V)
        assert G<11 and W<Q(93,1000)**2
        j,gd,eg,em=[Q(D['bridge'][k]) for k in ['j','G_relative','eps_grad','eps_mass']]
        assert (Q(reserve,10**6)-eg)/(1+gd)>Q(519 if reserve>20 else 0,1000)
        P,p,d,m,x=[Q(t,1000) for t in [pressure,price,charge,shift,goal]]
        assert 1/p+((1+j)*Q(93,1000)+j*Q(10,3))**2/d+G*Q(2,1000) < 1/P
        a=(m/(1+m*Q(2,1000))-d-em)/(1+j)
        assert a>x
        print('mass coefficient above',a*10**6//1,'millionths',flush=True)
        R=reduce_core(exe,rows,m)
        for i in ids:
            chi=flips[i]
            A,n,g=assemble(R,S,E,q,chi)
            _,sizes,_=reflection(S,E,q,chi)
            for h,b in enumerate(sizes):A[n+h,n+h]+=(b*ONE*(Q(1,PEN)-1/P))//1
            neg,lo,_,_=run_engine(exe,n+g,0,A)
            print('parity',chi,'traces',n,'auxiliary',g,'negative',neg,'least pivot',lo,flush=True)
            assert neg-g==int(sum(chi)==1)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    handle,name=tempfile.mkstemp(dir=BASE,prefix='.center-pivots-')
    os.close(handle)
    try:build(Path(name));run_center(Path(name))
    finally:Path(name).unlink(missing_ok=True)

