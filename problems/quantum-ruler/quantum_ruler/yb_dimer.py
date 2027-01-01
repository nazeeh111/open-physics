"""Field dependence of the two isolated-dimer fits for Yb2Be2SiO7."""
from fractions import Fraction as Q
from functools import lru_cache

from .dimer_bounds import I, minimum, maximum
from .geometry import DATA, down, up
from .spectra import read_json
from . import revival

TABLE = read_json(DATA/"yb.json")
MU = I(*TABLE["mu_B_meV_per_T"])
KB = Q("1.380649")/Q("16.02176634")  # exact SI constants in meV/K


def assignment(model, sub):
    if model not in ("1", "2") or sub not in ("A", "B"):
        raise ValueError("use fit 1 or 2, sublattice A or B")
    x, y, z = map(Q, TABLE["J_A_meV"][model])
    g = Q(TABLE["g_A"][int(sub == "B")])
    return ((x, y, z) if sub == "A" else (y, x, z)), g


@lru_cache(maxsize=256)
def _thermal(js, temperature):
    j, k, l = js
    d = (k-l)/4
    q = -(k+l)/4
    if d <= 0 or q < 0:
        raise ValueError("expected K>L and K+L<=0 in the nominal triplets")
    t = I(KB*temperature)
    sk, ck = (q/t).sc()
    gain = (j/(2*t)).exp()
    return t, I(d), gain*sk, gain*ck


def point(js, g, temperature, field):
    """Return both partial transpose blocks and a state in field coordinates."""
    t, d, s, c = _thermal(js, temperature)
    h = MU*g*field
    r = (d.square()+h.square()).sqrt()
    f, v = (r/t).sc()
    u, p = d*f/r, h*f/r
    z = v+c
    # Use determinants for small eigenvalues and small populations.
    pt_odd = (c-u)/(2*z)
    pt_even = (1+u.square()-s.square())/(2*z*(v+(p.square()+s.square()).sqrt()))
    return dict(concurrence=maximum(I(0), u-c, s-(1+u.square()).sqrt())/z,
                pt_min=minimum(pt_odd, pt_even),
                eigenvalue_floor=minimum((-r/t).exp(), c-s)/(2*z),
                diagonal=((v+p)/(2*z), c/(2*z), c/(2*z), (1+u.square())/(2*z*(v+p))),
                odd_coherence=s/(2*z), even_coherence=u/(2*z),
                yy=(s-u)/z, zz=(s+u)/z, xx=(v-c)/z, polarization=p/z)


def _bracket(test, lo, hi, step=Q(1, 10**13)):
    """Enclose an increasing sign transition using directed endpoint tests."""
    if test(lo).hi >= 0 or test(hi).lo <= 0:
        raise ArithmeticError("missing strict root bracket")
    while hi-lo > step:
        mid = (lo+hi)/2
        side = test(mid)
        if side.lo > 0:
            hi = mid
        elif side.hi < 0:
            lo = mid
        else:
            a, b = (lo+mid)/2, (hi+mid)/2
            if test(a).hi >= 0 or test(b).lo <= 0:
                raise ArithmeticError("insufficient precision for this root")
            lo, hi = a, b
    return I(lo, hi)


@lru_cache(maxsize=256)
def _zeeman_edges(js, temperature):
    t, d, s, c = _thermal(js, temperature)

    def u(h):
        r = (I(h).square()+d.square()).sqrt()
        return d*(r/t).sc()[0]/r

    a = u(Q(0))
    if a.lo > c.hi:
        return None  # already on the high-field entangled branch
    if a.hi >= c.lo:
        raise ArithmeticError("unresolved zero-field equality")
    low = a.square()+1-s.square()
    if low.hi < 0:
        left = _bracket(lambda h: u(h).square()+1-s.square(), Q(0), Q(2))
    elif low.lo > 0:
        left = I(0)
    else:
        raise ArithmeticError("unresolved zero-field equality")
    right = _bracket(lambda h: u(h)-c, Q(0), Q(2))
    return left, right


def _edges(js, g, temp):
    edges = _zeeman_edges(js, temp)
    if edges is None:
        return None
    low, high = (e/(g*MU) for e in edges)
    if low.hi >= high.lo:
        raise ArithmeticError("cannot resolve this narrow interval")
    return dict(enter_T=low.display(), leave_T=high.display(),
                width_T=((edges[1]-edges[0])/(g*MU)).display())


def _check(t, f):
    if not Q(".2") <= t <= 2 or not 0 <= f <= 8:
        raise ValueError("the tabulated study covers 0.2–2 K and 0–8 T along [110]")


def _designation(val):
    if val["pt_min"].lo >= 0:
        return "separable"
    if val["pt_min"].hi < 0:
        return "entangled"
    return "unresolved"


def pair(temp, field, model="1", sub="A"):
    _check(temp, field)
    js, g = assignment(model, sub)
    val = point(js, g, temp, field)
    return dict(material=TABLE["material"], kind="isolated-dimer prediction",
                source=TABLE["source"], field_direction=TABLE["field_direction"],
                model=model, sublattice=sub, g_x=str(g), J_meV=list(map(str, js)),
                temperature_K=str(temp), field_T=str(field), status=_designation(val),
                separable_interval=_edges(js, g, temp),
                pauli_frame="crystal x=[110], y=[-110], z=[001], polarization along x",
                pauli={k: val[k].display() for k in ("xx", "yy", "zz", "polarization")},
                pt_min=val["pt_min"].display(), concurrence=val["concurrence"].display(),
                eigenvalue_floor=val["eigenvalue_floor"].display(18))


def _box(orientation, temps, fields):
    """Enclose entire independent boxes, exploiting monotonicity of sinh(x)/x."""
    cfg = TABLE["sensitivity"]
    e = Q(cfg["exchange_radius_meV"])
    js = assignment("1", orientation)[0]
    j, k, l = [I(v-e, v+e) for v in js]
    d, q = (k-l)/4, abs((k+l)/4)
    t = KB*I(*temps)
    h = MU*I(*cfg["g_x"])*I(*fields)
    r = (d.square()+h.square()).sqrt()
    # Increasing in d and h, decreasing in t.
    u = d*I((I(r.lo)/t.hi).sc()[0].lo/r.lo, (I(r.hi)/t.lo).sc()[0].hi/r.hi)
    # cosh is increasing on the nonnegative arguments in this box.
    v = I((I(r.lo)/t.hi).sc()[1].lo, (I(r.hi)/t.lo).sc()[1].hi)
    if r.lo <= 0 or d.lo <= 0:
        raise ValueError("this sensitivity calculation requires K>L")
    sk, ck = (q/t).sc()
    gain = (j/(2*t)).exp()
    s, c = gain*sk, gain*ck
    # Lower bounds on the Bell excesses and the PPT gap. A negative gap
    # bound need not imply a negative actual gap.
    v_hi = v.hi
    z_hi = v_hi+c.hi
    aa = (s.lo-v_hi)/(2*z_hi)
    even = (u.lo-c.hi)/(2*z_hi)
    rb = (I(d.lo).square()+I(h.hi).square()).sqrt()
    x = I(r.lo)/t.hi
    sh, ch = x.sc()
    # u/v >= (d/r)_min tanh(r_min/t_max), c/v <= c_max/cosh_min
    ratio = c.hi/ch.lo
    positive = ((d.lo/rb.hi)*(sh/ch).lo-ratio)/(2*(1+ratio))
    pt1 = (c.lo-u.hi)/(2*z_hi)
    pt2 = (1+u.lo**2-s.hi**2)/(4*z_hi*v_hi)
    # Only use a positive bound. The other direction of division by
    # a denominator would be needed for quantitative negative values.
    return dict(odd_bell_excess=down(max(Q(0), aa), 12),
                even_bell_excess=down(max(Q(0), even, positive), 12),
                ppt_gap=down(max(Q(0), min(pt1, pt2)), 12),
                u=u.display(), s=s.display(), c=c.display())


def sensitivity():
    cfg = TABLE["sensitivity"]
    warm, cool = cfg["warm_K"], cfg["cool_K"]
    cold_sweep, outer = cfg["cool_T"], cfg["warm_outer_T"]
    a, b = cfg["warm_interval_T"], cfg["warm_inner_T"]

    def covers(t, limits):
        return dict(start=_box("A", t, [limits[0]]*2),
                    end=_box("A", t, [limits[1]]*2),
                    other_throughout=_box("B", t, limits))

    c, w = covers(cool, cold_sweep), covers(warm, outer)
    w["stripe"] = _box("A", warm, a)
    w["inner"] = _box("A", warm, b)
    dist = Q(cfg["cool_local_width_meV"])/(4*KB*Q(cool[0]))
    c["endpoint_trace_distance_upper"] = up(dist, 12)
    warm_debit = Q(cfg["warm_trace_distance"])
    w["ppt_debit_upper"] = up(Q("1.208")*warm_debit, 12)
    for rows, debit in ((c, dist), (w, warm_debit)):
        if min(Q(rows["start"]["odd_bell_excess"]), Q(rows["end"]["even_bell_excess"]),
               Q(rows["other_throughout"]["even_bell_excess"])) <= debit:
            raise ArithmeticError("the Bell tests have insufficient margin")
    if Q(w["stripe"]["ppt_gap"]) <= 0 or Q(w["inner"]["ppt_gap"]) <= Q(w["ppt_debit_upper"]):
        raise ArithmeticError("the partial transpose gap does not cover the proposed error")
    return dict(parameters=cfg, cool=c, warm=w)


def _gaps():
    levels = list(map(Q, TABLE["levels_meV"]))
    for fit in ("1", "2"):
        j, k, l = assignment(fit, "A")[0]
        vals = sorted([j/4+(k-l)*s/4 for s in (-1, 1)]+[-j/4+(k+l)*s/4 for s in (-1, 1)])
        if levels != [v-min(vals) for v in vals]:
            raise ArithmeticError("energy levels disagree with the ledger")
    return _bracket(lambda t: sum([(-e/(KB*I(t))).exp() for e in levels[1:]], I(0))-1,
                    Q(1), Q(2)).display()


def _parameters(t, model):
    sub = "A" if model == "1" else "B"
    js, g = assignment(model, sub)
    j, k, l = js
    level_crossing = (I((j/2-(k+l)/4)**2-((k-l)/4)**2)).sqrt()/(g*MU)
    other = "B" if sub == "A" else "A"
    return dict(model=model, changing_branch=sub, level_crossing_T=level_crossing.display(),
                A=_edges(*assignment(model, "A"), t), B=_edges(*assignment(model, "B"), t),
                other_g_x=str(assignment(model, other)[1]))


@lru_cache(maxsize=256)
def _target(t, field, model):
    js, g = assignment(model, "A" if model == "1" else "B")
    return point(js, g, t, field)


def endpoint_caps(t, field, model, error, first):
    """Outward one-sided design limits, not measurements or confidence bands."""
    row = _target(t, field, model)
    target = "odd_coherence" if first else "even_coherence"
    return dict(diagonal_caps=[up(min(Q(1), v.hi+error), 10) for v in row["diagonal"]],
                real_coherence_lower=down(row[target].lo-error, 10))


def example(temp=".25", field="2.90", model="1", error=".001", tv="0", regularity="continuous-full-rank"):
    t, f, e = map(Q, (temp, field, error))
    _check(t, f)
    if not 0 <= e <= Q(".1") or not f or model not in ("1", "2"):
        raise ValueError("specify a model, positive end field and feasible design errors")
    return dict(schema="qr-revival/1", kind="design",
                source=TABLE["source"]+" (printed fit "+model+", simulated endpoint targets)",
                sample="One resolved bond orientation, "+("A" if model == "1" else "B")+" in this convention",
                assumptions="Trial one-sided allowances of "+str(error)+
                    " on each population and each requested real coherence, with directed rounding. "
                    "The path and sampling assumptions must hold for individual physical pairs.",
                basis="Local X = -[001], Y = [-110], Z = [110] on both spins, positive field along Z",
                temperature_K=temp, field_T=["0", field], sampling_tv_upper=tv,
                start=endpoint_caps(t, Q(0), model, e, True),
                end=endpoint_caps(t, f, model, e, False),
                path=dict(regularity=regularity, eigenvalue_floor="0",
                          cross_norm_upper="0", measured_y_abs_upper="0", yy_slope_per_T_upper=None))


def _design():
    rows = []
    for t, b in ((".25", "2.90"), (".4", "3.55")):
        for model in ("1", "2"):
            for e in ("0", ".0001", ".0005", ".001", ".002", ".005", ".01", ".02"):
                data = example(t, b, model, e)
                out = revival.report(data)
                rows.append(dict(input=data, start=out["start"], end=out["end"],
                                 trial_error=e, model=model, lower=out["loss_and_return_fraction_lower"]))
    return rows


def phase_targets():
    """Illustrative absolute equal-time intensities in Pauli units per site."""
    t = Q(".4")
    rows = []
    for model in ("1", "2"):
        a, b = [point(*assignment(model, site), t, Q(0))["yy"] for site in ("A", "B")]
        ax, ay = map(Q, TABLE["g_A"][:2])
        const = (ay**2+ax**2)/2
        target, other = ay**2*a/2, ax**2*b/2
        rows.append(dict(model=model, yy_A=a.display(), yy_B=b.display(),
                         Qz=(const+target+other).display(), Qx=(const-target+other).display(),
                         contrast=(2*target).display()))
    pi = I("3.141592653589793238", "3.141592653589793239")
    return dict(temperature_K="0.4", field_T="0",
                Q_inv_Angstrom=(pi/Q(TABLE["intradimer_Angstrom"])).display(),
                assumptions="A parallel to x, equal populations, diagonal g, y analysis, no other correlations",
                predictions=rows)


def study():
    return dict(inputs=TABLE, kind="fitted isolated-dimer predictions and measurement designs",
                zero_field_separability_from_K=_gaps(),
                sweeps=[dict(temperature_K=t, zero_field_concurrence=point(
                    *assignment("1", "A"), Q(t), Q(0))["concurrence"].display(),
                    fits=[_parameters(Q(t), m) for m in ("1", "2")]) for t in TABLE["temperatures_K"]],
                phase=phase_targets(), sensitivity=sensitivity(), endpoints=_design())
