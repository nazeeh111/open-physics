"""Two-site graph of the uniform isotropic zero-field DIMPY ladder.

The all-distance proof uses two tilted rings and a reflection inequality.
Run python -m tools.verify ranges for the finite pressure comparisons.
No step converts a positive factor weight into pair entanglement.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json

from . import geometry as g
from . import field_filter
from .bridges import KB_LO
from .pair_grid import LIMIT as OTHER
from .spectra import KB_UP, _keys, number, _MISSING, require_report, same_json

LEG=Q(".248")
RUNG=Q(".227")
CONVENTION="DIMPY-uniform-isotropic-zero-field-bulk"


def _guard():
    field_filter._guard()
    if (field_filter.J0<15*KB_UP or
        field_filter.J1>15*KB_LO*Q("1.145") or field_filter.R1>15*KB_LO*Q(".65") or
        field_filter.J1>12*KB_LO*Q("1.44") or field_filter.R1>12*KB_LO*Q(".815") or
        not Q(".54")<=g.LEFT<=g.RIGHT<=Q(".62")):
        raise ValueError("temperature or ratio outside comparison coverage")


def _edge(floor,ceiling):
    if floor>ceiling:
        raise ArithmeticError("incompatible bounds")
    a,b=[max(Q(0),2*v-Q(1,2)) for v in (floor,ceiling)]
    status="entangled" if a else ("separable" if not b else "open")
    return dict(status=status,negative_dot_interval=[g.down(floor,7),g.up(ceiling,7)],
                concurrence_interval=[g.down(a,7),g.up(b,7)])


def table(temp):
    _guard()
    if type(temp) is not Q or temp<=0:
        raise ValueError("positive rational temperature in kelvin required")
    # A sign from the Marshall rotation and a separate energy witness.
    near=g.dimpy(temp) if temp<=3 else None
    ql=qr=Q(0)
    if near is not None:
        rung,leg=g.pair_floors(Q(near["energy_excess_upper"]),refined=True)
        ql,qr=max(ql,leg),max(qr,rung)
    u=LEG if temp>=15 else Q(3,4)
    v=RUNG if temp>=12 else Q(3,4)
    cells=dict(leg=_edge(ql,u),rung=_edge(qr,v),
          same_sublattice=_edge(Q(-1,4),Q(0)),
          far_leg=_edge(Q(0),min(OTHER,u)),
          far_cross=_edge(Q(0),min(OTHER,u,v)))
    a,b=cells["leg"]["status"],cells["rung"]["status"]
    status=("nearest neighbors only, every edge entangled" if a==b=="entangled" else
            "all pairs separable" if a==b=="separable" else "nearest neighbors only, some edges open")
    return dict(temperature_K=str(temp),graph=status,pairs=cells,
                comparison="Uniform range proof plus separate bounds on the nearest bonds.",
                rectangle_columns_lower=near["rectangle_columns"] if near else 0,
                factor_depth_lower=near["depth_lower"] if near else 1,
                scope="One ladder in the periodic bulk limit, positive temperature, zero field, only isotropic nearest-neighbor exchanges. The rectangle concerns every global decomposition. Pair claims concern the actual two-spin marginals.")


def classify(d,same_leg):
    if type(d) is not int or type(same_leg) is not bool or d<0 or (not d and same_leg):
        raise ValueError("two distinct sites and a nonnegative integer column separation required")
    if not d:
        return "rung"
    if d==1 and same_leg:
        return "leg"
    if (d%2==0)==same_leg:
        return "same_sublattice"
    return "far_leg" if same_leg else "far_cross"


def query(temp,d,same_leg):
    key=classify(d,same_leg)
    body=table(temp)
    body["selected"]=dict(column_offset=d,same_leg=same_leg,category=key,**body["pairs"][key])
    return body


def report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","normalization","temperature_K",
                "column_offset","same_leg"))
    if (data["schema"]!="qr-pair-map/1" or data["kind"] not in ("model","design")
        or data["normalization"]!=CONVENTION or
        not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("identify the ideal zero-field model and its physical assumptions")
    out=query(number(data["temperature_K"]),data["column_offset"],data["same_leg"])
    out.update(source=data["source"],kind=data["kind"],assumptions=data["assumptions"],
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("two-site report mismatch")
    return out


def study():
    return dict(normalization=CONVENTION,kind="model",
                source="Exchange rectangle from Schmidiger et al., arXiv:1306.1671, and the 70 mK reference from Phys. Rev. Lett. 111, 107202.",
                assumptions="Zero applied field. Periodic bulk of the isotropic two-exchange ladder. Spin temperature as specified. No additional interactions.",
                cases=[table(Q(t)) for t in (".07",".1",".15",".3","1.5","2.5","3","5","10","12","15","46.1","50","110")])
