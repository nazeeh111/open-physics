"""Exact diagnostics for the permutation ambiguity on even spin ladders.

See docs/rungs.md for both separability decompositions. The computations
here check masks, algebraic constants, measurement and perturbation margins.
"""
from decimal import Decimal
from fractions import Fraction as Q
from .geometry import down


def masks(m,model):
    """Return paired bit masks for the two legs, least-significant bit first."""
    if type(m) is not int or not 4<=m<=12 or m%2 or model not in ("E","O"):
        raise ValueError("use an even rung count from 4 through 12 and model E or O")
    u=(1<<m)-1
    parity=int(model=="O")
    doubled=[(s,s) for s in range(u+1) if s.bit_count()%2==0]
    singles=[(u^s,s) for s in range(u+1) if s.bit_count()%2==parity]
    return tuple(doubled+singles)


def swap(mask,index):
    x,y=mask
    f=(x^y)&(1<<index)
    return x^f,y^f


def support(m):
    """Check each single-rung conjugacy and commutation on generators."""
    d=2**m
    u=d-1
    E,O=[set(masks(m,k)) for k in ("E","O")]
    for i in range(m):
        if {swap(v,i) for v in E}!=O:
            raise ArithmeticError("swap equivalence failed")
    for family in (E,O):
        if len(family)!=d:
            raise ArithmeticError("unexpected mask count")
        # Span the even s space with the m-1 pairs incident to site zero.
        flip=(u,0) if family is E else (u^1,1)
        generators=[(s,s) for s in (1+(1<<j) for j in range(1,m))]+[flip]
        span={(0,0)}
        for x,y in generators:
            if any(((x&i).bit_count()+(y&j).bit_count())%2 for i,j in generators):
                raise ArithmeticError("noncommuting masks")
            span |= {(i^x,j^y) for i,j in span}
        if span!=family:
            raise ArithmeticError("unverified span")
    weights=sorted(i.bit_count()+j.bit_count() for i,j in E-{(0,0),(u,u)})
    return {str(k):2*weights.count(k) for k in sorted(set(weights))}


def _exact(value):
    """Print large powers exactly without changing the Python integer guard."""
    a,b=value.numerator,value.denominator
    text=format(Decimal(a),"f")
    return text if b==1 else text+"/"+format(Decimal(b),"f")


def compare(m,ratio):
    """Use exact e^(2J/kBT) to avoid classifying a rounded temperature."""
    if type(m) is not int or not 4<=m<=12 or m%2:
        raise ValueError("even rung count from 4 through 12 required")
    if type(ratio) is not Q or ratio<1:
        raise ValueError("expected a rational Boltzmann ratio of at least one")
    d=2**m
    L=d//4
    a=ratio**(d//2)-1
    t=(ratio-1)/(ratio+1)
    q=1-t
    p=a*q
    Z=(d+p)**2
    overlap=(1+a)**2/(L+a)**2
    selected=q*q*(L+a)**2/Z
    contrast=p/(d+p)
    negative=(q*q-p*p/d)/Z
    identity=(q*q-p*p/d)*(1-2*p*t/(q*q))
    if a*a<=d and (2*p*t>q*q or identity<0):
        raise ArithmeticError("separability decomposition failed")
    if (overlap>Q(1,L))!=(a*a>L) or (negative<0)!=(a*a>d):
        raise ArithmeticError("witness and threshold disagree")

    # Strict interior of the separation interval. A perturbation with
    # dimensionless norm below z/(1+z) changes R by at most z||R||.
    radius=Q(0)
    if a*a>L and a*a<d:
        scale=q*q*(1+a)**2
        weight=L+1-Q(2,L)
        z=min(identity/(d*d),selected*Z*(overlap-Q(1,L))/weight)/scale
        radius=z/(1+z)
    return dict(rungs=m,boltzmann_ratio=_exact(ratio),a=_exact(a),
                E="entangled" if a*a>L else "separable",
                O="entangled" if a*a>d else "separable",
                E_local_selection_probability=_exact(selected),E_conditional_fidelity=_exact(overlap),
                E_separability_ceiling=_exact(Q(1,L)),
                O_partial_transpose_test_eigenvalue=_exact(negative),
                O_identity_weight=_exact(identity/Z) if a*a<=d else None,
                Pauli_contrast=_exact(contrast),sufficient_error_strictly_below=down(contrast/2,9),
                dimensionless_perturbation_radius=down(radius,12),
                dimensionless_field_per_rung_radius=down(radius/m,12))


def report():
    examples=[compare(4,Q(x)) for x in ("1","11/10","7/6","5/4")]
    return dict(kind="constructed thermal Hamiltonians",rungs=4,spins=8,
                terms_by_order=support(4),
                masks={k:[list(v) for v in masks(4,k) if v not in ((0,0),(15,15))] for k in ("E","O")},
                identical="all spin insertions jointly missing at least one rung, with any rung-symmetric fields",
                E_separable_zero_field="16 J/(k_B T) <= log 3",
                O_separable_zero_field="16 J/(k_B T) <= log 5",
                decision_observable="Pauli X on every site of leg A at zero field",
                examples=examples)
