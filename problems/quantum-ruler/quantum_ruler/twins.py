"""Construct thermal counterexamples, never fitted microscopic Hamiltonians.

See docs/limits.md for the state, bright/dark subspaces and the invariance
proof. This file certifies scalar factors and rigorous worst-case errors.
"""
from fractions import Fraction as Q
from math import ceil
from .extent import sqrt_lower,sqrt_ceiling
from .geometry import down,up
from .spectra import KB_UP, _cos_point

GAP=Q("0.33")
ZERO=Q("1.55")
CURVE=Q("2.27")
RATIO=Q("1.42")
COLD=Q(".10")
SCALE=Q("0.0625")
CEILING=Q(4)


def _boltzmann(energy,t):
    """Upper bound on exp(-E/kBT). Round the inverse up at 110 decimal places."""
    if type(energy) is not Q or type(t) is not Q or not energy>0 or t<=0:
        raise ValueError("positive energy in meV and temperature in K required")
    x=energy/(KB_UP*t)
    base=Q(1)+x/(1<<22)
    scale=10**110
    y=ceil(scale/base)
    for _ in range(22):
        y=(y*y+scale-1)//scale
    return Q(y,scale)


def endpoint_state():
    """One four-spin cell, block weights 1, r, r, p and p*q at T=0.10 K."""
    r=_boltzmann(GAP,COLD)
    q=_boltzmann(ZERO,COLD)
    p=Q(1,30)
    # Odd, energy-folded masses in one component for the two selected lines.
    # The common factor for embedding this cell in a larger unit is suppressed.
    zl=1+5*p
    zu=zl+6*r+4*p*q
    zero=(5*p/(6*zu),5*p*(1+q)/(6*zl))
    pi=(1/(2*zu),(1+r)/(2*zl))
    ratio=pi[0]/zero[1],pi[1]/zero[0]
    # Weight fractions in the equal two-momentum quadrature of the two-rung cell.
    half_grid=(zero[1]+pi[1])/2
    if not (0<half_grid<Q(1,2) and Q("5.41")<GAP*ratio[0]<=GAP*ratio[1]<Q("6.49")):
        raise ArithmeticError("selected endpoints incompatible with the observed ratio envelope")
    # kBT log 30 lies strictly between .029 and .030 meV at this temperature.
    # e^x < 30 or > 30 are checked with a finite series and a geometric remainder.
    for e,conversion,above in ((Q(".029"), Q(".086173"), False),
                                (Q(".030"), KB_UP, True)):
        x=e/(conversion*COLD)
        term=total=Q(1)
        for j in range(1,31):
            term*=x/j
            total+=term
        if not (total>30 if above else total+term*x/(31-x)<30):
            raise ArithmeticError("activation bracket failed")
    return dict(kind="separable thermal construction",temperature_K=str(COLD),
                across_legs="separable",spin_rotation_invariant=True,
                selected_energies_meV=[str(ZERO),str(GAP)],activated_meV=["0.029","0.030"],
                q0_mass=[down(zero[0],12),up(zero[1],12)],
                qpi_mass=[down(pi[0],12),up(pi[1],12)],
                folded_mass_ratio=[down(ratio[0],12),up(ratio[1],12)],
                coefficient_for_unknown_json=[down(GAP*ratio[0],12),up(GAP*ratio[1],12)],
                parity_even_spectrum_unconstrained=True,
                extra_odd_transition_meV=["0.300","0.301"])


def _energy(c):
    return (GAP**2*(1-c)+ZERO**2*(1+c))/2+CURVE**2*(1-c*c)


def dispersion(n):
    """Closed intervals for the published central dispersion and relative residue."""
    if type(n) is not int or n<8 or n>4096 or n%2:
        raise ValueError("use a positive even period from eight to 4096")
    vertex=(ZERO**2-GAP**2)/(4*CURVE**2)
    rows=[]
    for j in range(n//2+1):
        c0,c1=_cos_point(Q(2*j,n))
        low=sqrt_lower(min(_energy(c0),_energy(c1)),14)
        high=sqrt_ceiling(_energy(min(c1,max(c0,vertex))),14)
        if not 0<low<=high<3:
            raise ArithmeticError("energy envelope")
        lo=SCALE*(1+RATIO*(1-c1))/high
        hi=SCALE*(1+RATIO*(1-c0))/low
        if not 0<lo<=hi<=1:
            raise ArithmeticError("bright-state norm")
        rows.append(dict(q_over_pi=str(Q(2*j,n)),
                         energy_meV=[down(low,9),up(high,9)],
                         bright_probability=[down(lo,10),up(hi,10)]))
    return rows


def band(n=32):
    """Odd sector at every point of a periodic grid for one longitudinal probe."""
    spec=dispersion(n)
    if GAP>=ZERO or not SCALE*(1+2*RATIO)<GAP:
        raise ArithmeticError("pole choices")
    u=n*_boltzmann(GAP,COLD)
    tail=_boltzmann(CEILING,COLD)
    # The spectator Hilbert space grows, so a fixed dark energy need not work
    # at arbitrarily large n. In that case choose a higher dark energy.
    if u>=1 or tail*(1<<(2*n-1))>=Q('0.01'):
        raise ValueError("dark-state cap too weak at this size, use a smaller grid")
    loss=u+u*u/(4*(1-tail))+tail*(1<<(2*n-1))
    # Vacuum-normalized partition function lies between 1 and 1+loss.
    ground=1/(1+loss)
    leaked=Q(n,2)*loss
    return dict(kind="one-component construction",rungs=n,temperature_K=str(COLD),
                q_grid="2 pi j/N, negative momenta by reflection",
                energy_band_meV=["0","3"],unobserved_energy_meV=str(CEILING),
                relative_scale_meV=str(SCALE),dispersion=spec,
                thermal_outside_vacua_upper=up(loss,28),
                extra_positive_mass_per_mode_upper=up(leaked,28),
                per_mode_pole_multiplier_lower=down(ground/4,24),
                entangled_twin_genuine_weight_lower=down(2*ground-1,24),
                twin_pair_marginals="separable" if ground>=Q(2,3) else "unresolved",
                matched_observable="all longitudinal spin correlations",
                warning="not an isotropic identification or a fit to detector counts")


def encoded(r=Q(1,2)):
    """Twin couplings U=J in the four-body model. r=exp(-J/kBT)."""
    if type(r) is not Q or not 0<=r<=1:
        raise ValueError("use 0 <= exp(-J/kBT) <= 1")
    g=1+3*r
    b=3*r+5*r**3
    # Multiply the partition function and numerator by r^2 to include r=0.
    z=g*g*(1+r*r)**2
    active=z/(z+r*r*(4*g*b+b*b))
    f=1/(1+r*r)**2
    contrast=active*(2*(1-r*r)/(1+r*r)-1)
    return dict(kind="zero-field four-body construction",boltzmann=str(r),
                conditional_logical_overlap=str(f),doublet_probability=str(active),
                cross_matching="entangled" if 2*f>1 else "separable",
                within_matching="separable",bond_test_margin=str(contrast),
                bond_test="excluded" if contrast>0 else "unresolved")


def report():
    return dict(endpoint=endpoint_state(),band=band(),
                exchange_twins=[encoded(Q(x)) for x in ("0","1/2","3/5","2/3","1")])
