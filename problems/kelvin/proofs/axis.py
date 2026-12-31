"""Endpoint inequalities in the reflected subspaces used by the axis interpolation."""
from double import *
from collections import namedtuple
Line=namedtuple('Line','center sectors reserve shift aux price charge mass grad')
# Units are thousandths, except the deliberately small gradient reserve in millionths.
cases=(
    Line(4,(1,2,5,6),20,491,350,400,29,460,0),
    Line(0,(1,2,4),20,2295,500,570,43,2240,0),
    Line(0,(3,5,6,7),20,3450,500,0,0,3400,0),
    Line(4,(3,7),20,3450,500,0,0,3400,0),
    Line(0,(3,5,6),520000,1200,500,0,0,1196,519),
)
def losses(D,L,G,W):
    j,gd,eg,em=[Q(D['bridge'][k]) for k in ['j','G_relative','eps_grad','eps_mass']]
    assert G<11 and W<Q(9,1000)
    K=Q(1,1000)
    base=Q(L.reserve,10**6)
    assert (base-eg)/(1+gd)>Q(L.grad,1000)
    f=Q(2,5) if L.price else Q(0)
    lam,p,p1,d=map(lambda x:Q(x,1000),(L.shift,L.aux,L.price,L.charge))
    if L.price:
        assert Q(95,1000)**2>W and Q(10,3)**2>G
        assert 1/p1+((1+j)*Q(95,1000)+Q(10,3)*j)**2/d+11*K/f < 1/p
    m=(lam/(1+lam*K/(1-f))-d-em)/(1+j)
    assert m>Q(L.mass,1000),(L,m)
    print('usable mass coefficient in millionths',m*10**6//1,flush=True)
def run_axes(exe):
    D=src();S,E=geometry(D)
    cache=None;oldkey=None
    for L in cases:
        if cache!=L.reserve:
            rows,V=reconstruct(D,improve=True,reserve=Q(L.reserve,10**6))
            G,W=volumes(S,V)
            cache=L.reserve
        losses(D,L,G,W)
        if oldkey!=(cache,L.shift):
            R=reduce_core(exe,rows,Q(L.shift,1000))
            oldkey=cache,L.shift
        q=flips[L.center];p=Q(L.aux,1000)
        for i in L.sectors:
            chi=flips[i]
            A,n,g=assemble(R,S,E,q,chi)
            _,sizes,_=reflection(S,E,q,chi)
            assert g==0 or L.price
            for h,b in enumerate(sizes):A[n+h,n+h]+=(b*ONE*(Q(1,PEN)-1/p))//1
            neg,lo,_,_=run_engine(exe,n+g,0,A)
            print('phase',q,'parity',chi,'traces',n,'auxiliary',g,'negative',neg,'least pivot',lo,flush=True)
            assert neg-g==int(not any(q) and sum(chi)==1)
    # Off-diagonal shape pairing and normal moments, in physical units.
    t,u=Q(89,100),Q(83,100)
    low=(10*t*(1-t)+7*u*(1-u))/3
    assert low>Q(655,1000)
    assert Q(126,100)/6==Q(21,100)
    s=Q(71,10);eta=Q(519,1000)
    # Increasing D, decreasing s only improve the denominator.
    den=eta*(s-low)-(s/2-low)
    c=Q(1196,1000)-Q(21,100)*eta/den
    assert den>0 and c>Q(95,100)
    print('translation-eliminated shear mass bound in millionths',c*10**6//1)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    handle,name=tempfile.mkstemp(dir=BASE,prefix='.axis-pivots-')
    os.close(handle)
    try:build(Path(name));run_axes(Path(name))
    finally:Path(name).unlink(missing_ok=True)

