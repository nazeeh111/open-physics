"""Two analytically solvable thermal controls for finite-support probes."""
from fractions import Fraction as Q
from quantum_ruler.spectra import cos_range
from quantum_ruler.geometry import down, up


def _case(description,positions,count,span):
    return dict(schema="qr-window/1",kind="simulation",source=description,
                state="spin-half-trace",geometry="dephased-chain",columns="bulk",positions=positions,
                goal=dict(count=count,span=span,run=1,anchors=[]))


def diluted():
    """Two interleaved families of white-noise-diluted eight-spin singlets."""
    lam=Q(16,25)
    eps=Q(1,3000)
    g=lam**2/(lam+2*(1-lam)/256)
    data=_case("Constructed thermal state of independent eight-spin blocks at stride two. "
               "All two-spin marginals are separable. Intervals are placed around analytic "
               "values with radius 1/3000. See docs/probes.md.",list(range(0,20,2)),3,4)
    obs={}
    for j in range(10):
        local=Q(1) if j==0 else -Q(1,2) if j%2 else Q(1,3)
        c=g*local*max(0,8-j)/8
        obs[str(2*j)]=[str(c-eps),str(c+eps)]
    data["moments"]=obs
    return data


def dimers():
    """Eight-site periodic chain with four disjoint thermal dimers."""
    source=("Controlled eight-site ring. Four independent antiferromagnetic dimers, "
            "gap 1 meV, 0.3 K, simulated calibrated energy intervals at seven momenta. "
            "All unmeasured weight may move. See docs/probes.md.")
    data=_case(source,[0,1],2,1)
    data["columns"]=8
    cells=[dict(id=f"mode{i}",channel="chain",q_pi=[str(Q(i,4))]*2,
                min_abs_E_meV="0.90") for i in range(1,8)]
    cells.append(dict(id="tail",channel="chain",q_pi=[0,2],min_abs_E_meV=0,unseen=True))
    observations=[]
    for i,cell in enumerate(cells[:-1],1):
        lo,hi=cos_range(Q(i,4),Q(i,4),1)
        bounds=[down((1-hi)/32-Q("0.0003"),8),up((1-lo)/32+Q("0.0003"),8)]
        response={v["id"]:["0.995","1.005"] if v is cell else ["0","0.002"] for v in cells}
        observations.append(dict(id=f"detector{i}",bounds=bounds,response=response))
    data["spectrum"]=dict(schema="qr-spectrum/1",kind="simulation",source=source,
                          geometry="chain",components="trace/3",state="spin-gibbs",
                          normalization="symmetrized-per-spin",temperature_upper_K="0.3",
                          distances=[1],cells=cells,observations=observations)
    return data
