"""Certified concurrence in a magnetic field via free energy comparison."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from .thermal import log_partition
from .geometry import constants,down,up
from .plaquettes import costs, weight


def plaquette(j, r):
    """Four-spin singlet product trial vector (1, -sqrt(3)/12)."""
    return (-3*r/2 - j/4 + (r/2-j)/48)/(4*(1+Q(1,48)))


def warm_trial(j, r, h, temp):
    """Independent rungs with singlet probability 4/5 and t+ probability 1/5."""
    p = Q(1,5)
    # Binary entropy of 1/5 > 0.5004 nats.
    return r*(p-Q(3,4))/2 - h*p/2 + j*p*p/4 - temp*Q(5004,20000)


@lru_cache(None)
def reference(j, r, h, t, width=4):
    """Lower free energy per spin, in kelvin."""
    if min(t, j, r) <= 0 or not 2 <= width <= 5:
        raise ValueError("invalid thermal window")
    b = [j*width/(t*(width-1))]*(width-1)
    v = [r/t]*width
    return -t*log_partition(b, v, h/t)/(2*width)


def box_bound(fields, temp, j_box, r_box, g_box, width=4, warm=False):
    """Every lower bound holds simultaneously for the supplied parameter box."""
    if (min(fields) < 0 or temp <= 0 or
            any(len(b) != 2 or not 0 < b[0] <= b[1] for b in (j_box, r_box, g_box))):
        raise ValueError("invalid field or box")
    a,b=map(Q,constants()["field_trial"])
    hotter=Q(5) if warm else Q(5,2) if temp>Q(1,2) else Q(9,4)
    if hotter<=temp:
        raise ValueError("need a hotter comparison state")
    out = []
    for field in fields:
        r0,x=(Q(6),Q(43,100)) if warm else (Q(7)+(7-field)*Q(5,2), Q(1,2))
        if not 0<r0<r_box[0]:
            raise ValueError("the reference needs weaker rung coupling")
        h_box = (field*g_box[0]*Q(67171,100000),field*g_box[1]*Q(67172,100000))
        cases = []
        for j,r,h in product(j_box, r_box, h_box):
            dr = r-r0
            f = reference(j, r0, h-x*dr, temp, width)
            upper = warm_trial(j,r,h,temp) if warm else a*j+b*r
            margin = f-upper-dr*(1+2*x*x)/8
            c=margin*4/(dr*(1-x*x))
            # Upper ideal energy from a hotter uniform-field pressure bound.
            f_hot=reference(j,r,h,hotter,width)
            u=(hotter*upper-temp*f_hot)/(hotter-temp)
            bsep,ground=costs(j,r,h)
            cases.append((c,margin,weight(u,bsep,ground),bsep-u,u))
        gme=max(Q(0),min(row[2] for row in cases))
        gap=min(row[3] for row in cases)
        detail=dict(reference_temperature_K=str(hotter),
                    four_spin_test="excluded" if gme>0 else "unresolved",
                    four_spin_weight_lower=down(gme,7),
                    biseparable_margin_K=down(gap,8),
                    four_spin_debit_limit_K_per_spin=down(max(Q(0),gap)*(1-temp/hotter),8),
                    witness_r0_K=str(r0),witness_x=str(x))
        out.append((field,max(Q(0),min(row[0] for row in cases)),min(row[1] for row in cases),detail))
    return out


def near_saturation(j_max, r_max, g_min, field, temp):
    """Concurrence ceiling in the U(1) ladder at high field, all inputs exact."""
    if any(type(v) is not Q or v <= 0 for v in (j_max,r_max,g_min,field,temp)):
        raise ValueError("expected positive rational parameters")
    gap = g_min*field*Q("0.67171")-r_max-2*j_max
    exponent = gap/temp-1
    if exponent <= 0:
        return Q(1)
    term = total = Q(1)
    for k in range(1,80):
        term *= exponent/k
        total += term
    return min(Q(1),2/total)
