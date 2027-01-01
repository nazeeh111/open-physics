"""A static control with separable pairs on every cross-leg bond."""
from fractions import Fraction as Q
import numpy as np

from quantum_ruler.geometry import LEFT, up, down
from quantum_ruler.spectra import cos_range


def swapped(basis, index, i, j):
    d=((basis>>i)^(basis>>j))&1
    return d,index[basis^(d*((1<<i)|(1<<j)))]


def moments():
    # Eight rungs. A fixed integer vector is generated deterministically,
    # without using eigensolver convergence or identifying the ground state.
    basis=np.array([i for i in range(1<<16) if i.bit_count()==8],dtype=np.int64)
    index=np.zeros(1<<16,dtype=np.int64)
    index[basis]=np.arange(len(basis))
    bonds=[(5,i,i+2) for i in range(14)]+[(2,i,i+1) for i in range(0,16,2)]
    rows=[(k,*swapped(basis,index,i,j)) for k,i,j in bonds]
    v=np.ones_like(basis)
    # Each numerator is bounded by 2*86*10^12+86*10^6.
    for _ in range(240):
        v=sum(k*d*(v+v[s]) for k,d,s in rows)
        t=v.max()
        v=(v*10**6+t//2)//t
    parity=sum((basis>>i)&1 for i in range(16) if (i%2+i//2)%2==0)
    v*=1-2*(parity&1)
    if abs(v).max()>10**6 or not np.array_equal(v,v[::-1]):
        raise ArithmeticError("control-state symmetry or scale")
    norm=int(v@v)
    def bond(i,j):
        if i==j:
            return Q(3,4)
        _,s=swapped(basis,index,i,j)
        return Q(int(v@v[s]),2*norm)-Q(1,4)
    def mean(d,cross):
        # Count directed pairs within a tile. Discarded pairs across
        # independently twirled tiles have zero scalar product.
        return sum(bond(i,i+2*d+(1-2*(i%2))*cross) for i in range(16-2*d))/16
    a,b=([mean(d,c) for d in range(8)] for c in [0,1])
    if a[0] != Q(3,4) or min(b)<=-Q(1,4):
        raise ArithmeticError("a cross-leg pair might be entangled")
    return a,b


def generate():
    a,b=moments()
    energy=a[1]+LEFT*b[0]/2
    target=Q(3,4)+Q(3,8)*LEFT-energy
    # One measured nonnegative weighted sum. The certified amplitude
    # interval already includes the small uncertainty in the control.
    row=dict(id="weighted",bounds=[down(target-Q(1,1000),6),up(target+Q(1,1000),6)],response={})
    cells=[]
    for channel in ('odd','even'):
        for i in range(9):
            q=Q(i,8)
            name=channel+str(i)
            cells.append(dict(id=name,channel=channel,q_pi=[str(q)]*2,min_abs_E_meV=0))
            lo,hi=cos_range(q,q,1)
            shift=LEFT if channel=='odd' else 0
            row['response'][name]=[str(Q(3,2)*(1-hi+shift)),str(Q(3,2)*(1-lo+shift))]
        name=channel+'-tail'
        cells.append(dict(id=name,channel=channel,q_pi=[0,2],min_abs_E_meV=0,unseen=True))
        row['response'][name]=[0,0]
    data=dict(schema="qr-spectrum/1",kind="simulation",
              source="Integer two-tile control, all cross-leg pair states separable. See docs/static.md.",
              geometry="ladder",periodic_columns=16,components="trace/3",
              state="static-only",normalization="symmetrized-per-spin",temperature_upper_K="1",
              distances=[0,1],cells=cells,observations=[row])
    # Independent intensity accumulation by parity. Exchange of legs in
    # the control gives no parity interference.
    data.update(coherence_cap=0,coherence_justification="Separated Fourier powers in a constructed state.")
    return data, dict(leg_correlations=list(map(str,a)),cross_leg_correlations=list(map(str,b)),
                      energy=str(energy),weighted_sum=str(target))


if __name__=="__main__":
    import json
    print(json.dumps(generate()[0],indent=2))
