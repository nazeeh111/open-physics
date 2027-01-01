"""Component-sensitive Fisher witnesses and spatial exclusions for spin half.

Fisher density means a convex average of the spin-direction densities, with
sine and cosine quadratures added. The temperature-dependent spectral
conversion and the identification of the effective spin operators are external.
"""
from fractions import Fraction as Q
from math import ceil
from .geometry import constants, down


def cap(k, axes, regional=False):
    """All-phase Fisher density cap for at most k spins of one pure factor.

    If regional is True, the spins can have partners outside the counted
    region. Their reduced state need not be pure even for k=1.
    """
    if type(k) != int or k < 1 or type(axes) != int or axes not in (1,2,3):
        raise ValueError("use a positive size and one, two or three directions")
    if axes==1:
        return Q(k)
    if axes==2:
        return Q(k+2,2)-Q(k%2,2*k)
    if k==1 and not regional:
        return Q(2,3)
    # Pure trimers cannot outperform singlet pairs in the spin trace.
    # A trimer with an external purifying system needs the old ceiling.
    if k==3 and not regional:
        return Q(2)
    return Q(k+4,3)-Q(2*(k%2),3*k)


def split(weights):
    """Nested equal-direction weights for a positive normalized spin response."""
    if (len(weights)!=3 or any(not isinstance(x,Q) or x<0 for x in weights)
            or sum(weights)!=1):
        raise ValueError("need three nonnegative exact directional weights adding to one")
    a,b,c=sorted(weights,reverse=True)
    return a-b, 2*(b-c), 3*c


def sensor(label):
    """Vertices of allowed sets. Each vertex is one set of axis weights."""
    eq={"one":(Q(1),Q(0),Q(0)), "two":(Q(1,2),Q(1,2),Q(0)),
        "trace":(Q(1,3),)*3}
    if label in eq:
        return [eq[label]]
    # Equal angular coverage, same spatial phases modulo reversal, unpolarized
    # in-plane scattering. No assumption that the spin state is isotropic.
    if label not in ("star","star-box"):
        raise ValueError("unknown response")
    ratios = (Q(3,5),) if label=="star" else (Q(3,8),Q(6,7))
    return [(1/(2*(1+t*t)),1/(2*(1+t*t)),t*t/(1+t*t)) for t in ratios]


def weighted(weights, ceilings):
    return sum(a*b for a,b in zip(split(weights),ceilings,strict=True))


def size_cap(k, responses, regional=False):
    return max(weighted(w,[cap(k,i,regional) for i in range(1,4)]) for w in responses)


def inverse(lower, responses, regional=False):
    if type(lower) is not Q or lower < 0:
        raise ValueError("need an exact nonnegative Fisher density")
    lo,hi=0,max(1,ceil(3*lower))
    while hi-lo>1:
        mid=(hi+lo)//2
        if size_cap(mid,responses,regional) < lower:
            lo=mid
        else:
            hi=mid
    return hi


def triangle_cap(squared, responses):
    if squared not in (7,9):
        raise ValueError("no proof for this diameter")
    t=constants()['triangular']
    return max(weighted(w,[Q(t[f"{a}:{squared}"]) for a in range(1,4)])
               for w in responses)


def fisher(lower, response="trace", patch=False):
    """Turn a calibrated lower bound into a statement about all decompositions."""
    responses=sensor(response)
    k=inverse(lower,responses)
    region=inverse(lower,responses,True)
    out=dict(response=response, density_lower=str(lower),
             depth_lower=k,previous_cap=str(size_cap(k-1,responses)) if k>1 else None,
             intersection_if_dephased=region)
    if patch:
        tests={s:triangle_cap(s,responses) for s in (7,9)}
        out["patch_caps"]={str(s):str(t) for s,t in tests.items()}
        out["planar_diameter_squared_or_interlayer_lower"]=max(
            [s for s,t in tests.items() if lower>t],default=0)
    return out


def study(cfg, patch=False):
    """Single-error and joint scale sensitivities, with no confidence assigned."""
    rows=[]
    modes=["one","two","trace"]+(["star","star-box"] if patch else [])
    for temp, center, err in cfg["nqfi"]:
        for e,scale in ((0,'1'),(1,'1'),(2,'1'),(1,'.90'),(2,'.90'),(1,'.80'),(2,'.80')):
            lower=max(Q(0),Q(scale)*(Q(center)-e*Q(err)))
            rows.append(dict(temperature_K=temp,error_multiple=e,scale_lower=scale,
                             density_lower=down(lower,5),
                             bounds=[fisher(lower,mode,patch) for mode in modes]))
    return dict(kind="reported Fisher density sensitivity",settings=cfg["nqfi"],
                rows=rows)
