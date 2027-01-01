"""Four-spin witness for a second, anisotropic, BPCB exchange model.

All bounds are per physical spin, in kelvin. See docs/twists.md.
"""
from fractions import Fraction as Q
from .geometry import constants, down, up
from .plaquettes import weight

# Test exchanges are analyst choices. This angle is not the fitted DM angle.
J = Q("3.30")
R = Q("10.62")
TAN = Q(4,25)
COS = (1-TAN*TAN)/(1+TAN*TAN)
SIN = 2*TAN/(1+TAN*TAN)
C0,S0 = Q(".987"),Q(".158")
TEMP = Q(".35")
SHIFT = Q("1.65")
HMAX = Q("8.648")
GROUND_CAP=Q("-4.50")
FIXED_SPLIT_CAP = Q("-4.025")  # lower bound for all single-spin splits

# A proof on this slightly larger set covers q = D^2/(4J).
BOX = ((Q("3.54"),Q("3.56")), (Q("1.42"),Q("1.46")),
       (Q(".141"),Q(".151")), (Q("12.76"),Q("12.78")))


def polygon(k):
    """Adjacent tangent intersections in the positive quadrant."""
    for i in range(k):
        u,v=Q(i,k),Q(i+1,k)
        yield (u+v)/(1+u*v),(1-u*v)/(1+u*v)


def rung_product(h,y,a):
    """Two free scalar parameters, each setting proves a lower bound."""
    x=(h-J*y*C0)/R
    if not 0<=x<=1 or y<0 or a<=0:
        raise ValueError("outside tangent domain")
    k0=-3*R/4-J*y*y/4-J*y*S0*a/2
    k1=R*(1-x*x)/2-J-J*y*S0/a
    k2=J/2+J*y*S0/(2*a)
    return (k0-min(0,k1)**2/(4*k2))/2


def leg_product(h,x):
    if not 0<=x<=1:
        raise ValueError("invalid tilt")
    return (-J/2-J*x*x-2*J*x*S0-R/4-J*J*(1-x*x)**2/R
            -(h-2*J*x)**2/(2*R))/2


def split_thresholds(h):
    if not isinstance(h,Q) or not 0<=h<=HMAX:
        raise ValueError("field outside verified range")
    # Concavity and spin reversal extend each restricted minimum to lower h.
    pts=[(0,1), (Q('.01'),Q('.42')), (Q('.07'),Q('.55')),
         (Q('.13'),Q('.66')), (Q('.18'),Q('.70')), (Q('.23'),Q('.73'))]
    rung=max(rung_product(h,Q(y),Q(a)) for y,a in pts if J*y*C0<=h)
    leg=max(leg_product(h,Q(i,20)) for i in range(21))
    diagonal=(-J/2-R/4-h*h/(2*R))/2
    return {"rung":rung, "leg":leg, "diagonal":diagonal,
            "one_spin":FIXED_SPLIT_CAP}


def anisotropic(field,extra=Q(0)):
    """Any twist axis, 0 to 0.35 K. Local claim uses the translation-invariant limit."""
    if type(field)!=Q or not 0<=field<=7 or type(extra)!=Q or extra<0:
        raise ValueError("field in [0,7] T, nonnegative extra energy in K per spin")
    h=max(Q(0),field*Q("2.19")*Q(".67172")-SHIFT)
    thresholds=split_thresholds(h)
    b=min(thresholds.values())
    g=GROUND_CAP
    u=Q(constants()["twist_upper"])+extra
    p=weight(u,b,g)
    return dict(kind="anisotropic model",material="BPCB",field_T=str(field),
                temperature_ceiling_K="0.35",test_field_ceiling_K=up(h,8),
                split_floors_K={k:down(v,9) for k,v in thresholds.items()},
                energy_upper_K=up(u,9),other_K_per_spin=str(extra),
                biseparable_margin_K=down(b-u,9),four_spin_weight_lower=down(p,8),
                four_spin_test="excluded" if p>0 else "unresolved")
