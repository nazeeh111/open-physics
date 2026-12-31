"""The two remaining endpoint sectors and their exact flux price tradeoff."""
from axis import *
def longitudinal(exe):
    D=src();S,E=geometry(D)
    rows,V=reconstruct(D,improve=True,reserve=Q(2,100000))
    G,W=volumes(S,V)
    for L in [Line(0,(0,4),20,2800,750,850,75,2700,0),
              Line(4,(0,4),20,1788,1000,1120,120,1650,0)]:
        losses(D,L,G,W)
        R=reduce_core(exe,rows,Q(L.shift,1000))
        q=flips[L.center];p=Q(L.aux,1000)
        for i in L.sectors:
            chi=flips[i]
            A,n,g=assemble(R,S,E,q,chi)
            _,sizes,_=reflection(S,E,q,chi)
            for h,b in enumerate(sizes):A[n+h,n+h]+=(b*ONE*(Q(1,PEN)-1/p))//1
            neg,lo,_,_=run_engine(exe,n+g,0,A)
            print('phase',q,'parity',chi,'traces',n,'auxiliary',g,'negative',neg,'least pivot',lo,flush=True)
            assert neg-g==int(not any(q) and sum(chi)==1)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    handle,name=tempfile.mkstemp(dir=BASE,prefix='.longitudinal-pivots-')
    os.close(handle)
    try:build(Path(name));longitudinal(Path(name))
    finally:Path(name).unlink(missing_ok=True)

