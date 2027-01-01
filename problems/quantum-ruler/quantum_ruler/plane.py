"""Branching entanglement witnesses for a square net of spin halves."""
from fractions import Fraction as Q

from .geometry import constants, down, up
from .spectra import KB_UP


def tile_energy():
    """Construct a 4 by 4 integer trial and evaluate its reflected tiling."""
    import numpy as np
    basis = np.array([x for x in range(1<<16) if x.bit_count()==8], dtype=np.int64)
    sites = np.arange(16)
    z = 2*((basis[:,None]>>sites)&1)-1
    deg = np.zeros(16, dtype=np.int64)
    diag = np.zeros(len(z), dtype=np.int64)
    edges = []
    for i in range(16):
        for j in [i+1,i+4]:
            if j>=16 or (j==i+1 and i%4==3):
                continue
            deg[i]+=1
            deg[j]+=1
            diff = np.flatnonzero(z[:,i] != z[:,j])
            edges.append((diff,np.searchsorted(basis,basis[diff]^(1<<i)^(1<<j))))
            diag += z[:,i]*z[:,j]
    # Hopping is negative in the Marshall basis. A boundary field only
    # searches for an integer trial; it never occurs in the expectation.
    stagger = np.array([(-1)**(i//4+i%4) for i in range(16)], dtype=np.int64)
    w = 4-deg
    diagonal = 50*(24-diag) + 40*(sum(w)+z@(stagger*w))
    vec = np.ones(len(z),dtype=np.int64)
    for _ in range(175):
        y = diagonal*vec
        for ii,jj in edges:
            y[ii] += 100*vec[jj]
        unit = (int(y.max())+999999999)//1000000000
        vec = y//unit
    # Bound above: update < (2400+1280+2400)*10^9; integer contraction
    # below uses unbounded Python integers, including its normalization.
    v = list(map(int,vec))
    norm = sum(a*a for a in v)
    if norm==0 or len(edges)!=24:
        raise ArithmeticError("invalid square tile")
    h4 = sum(int(x)*a*a for x,a in zip(diag,v))
    h4 -= 2*sum(v[i]*v[j] for ii,jj in edges for i,j in zip(ii,jj))
    m2 = [sum(int(x)*a*a for x,a in zip(row,v)) for row in z.T]
    boundary = sum(int(count)*a*a for count,a in zip(w,m2))
    return (Q(h4,4*norm) - Q(boundary,8*norm**2))/16


def plane_direct(upper):
    if not isinstance(upper, Q):
        raise TypeError("exact energy per spin required")
    table = constants()['plane']
    c, b = Q(table['curve']),Q(table['bulk'])
    if upper < b:
        raise ValueError("inconsistent square-lattice data")
    gap = max(Q(0),c-upper)
    # A site of internal degree >=3 witnesses a T or a plus in a single
    # product factor. A greedy deletion costs <= 2 edges per such site.
    return dict(energy_upper=up(upper,9), curve_energy_lower=down(c,8),
                decision="excluded" if gap>0 else "unresolved",
                junction_sites_lower=down(gap*2/3,8),
                sites_in_branched_components_lower=down(gap/(c+Q(3,4)),8),
                mean_entangled_edge_fraction_lower=down(max(Q(0),-upper-Q(1,2)),8))


def cftd(temp, j_min, dm=Q(0), other=Q(0)):
    if (not all(isinstance(t,Q) for t in (temp,j_min,dm,other)) or
            min(temp,dm,other)<0 or j_min<=0):
        raise ValueError("invalid plane inputs")
    table = constants()['plane']
    b, trial = Q(table['bulk']), Q(table['trial'])
    theta = KB_UP*temp/j_min
    options = []
    for beta, p in table['pressure'].items():
        beta = Q(beta)
        for mul in ((0,) if dm == 0 else (2,3,4,5,6,8,10,16,32)):
            den = 1-theta*beta-(Q(1,mul) if mul else 0)
            if den > 0:
                num = trial-b+other/j_min+theta*(Q(p)+beta*b)
                num += Q(613,2000)*mul*(dm/j_min)**2
                options.append((b+num/den,beta,mul))
    u, beta, mul = min(options)
    result = plane_direct(u)
    result.update(material="CFTD",kind="model",temperature_K=str(temp),
                  j_min_meV=str(j_min),other_meV_per_spin=str(other),dm_meV=str(dm),
                  beta=str(beta),dm_multiplier=mul)
    return result
