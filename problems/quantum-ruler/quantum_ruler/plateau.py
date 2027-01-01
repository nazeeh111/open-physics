"""A small field response can force entanglement on specified bonds.

Compare Gibbs states with trial states preserving all unknown rung
energies. No partition function is estimated. All calculations are
rational, including the proof of each many-spin exchange inequality.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json

from .geometry import DATA, down, up
from .plateau_ring import lines
from .spectra import _keys, _MISSING, number, read_json, same_json

SOURCE = read_json(DATA/"plateau.json")
LOG3, LOG4 = Q("1.098613"), Q("1.386295")   # upper bounds
MU = Q(".67171")  # lower bound for mu_B/k_B in K/T
ZERO, ONE, HALF = Q(0), Q(1), Q(1, 2)


def _sine(x):
    # sin(pi x)/pi, reduced to a positive first quadrant.
    # Alternating Taylor lower sum through degree 15.
    u = min(x, ONE-x)*Q("3.14159265358979")
    term = value = u
    for i in range(2, 16, 2):
        term = -term*u*u/(i*(i+1))
        value += term
    v = value/Q("3.14159265358980")
    return Q(int(v*10**10), 10**10)


# Densities of the explicit trial states, including the half-triplet
# decision threshold. Between nodes, mix adjacent preparations.
@lru_cache(maxsize=1)
def sea():
    return tuple((Q(j, 24), _sine(Q(j, 24))) for j in range(25))


def _cells(reward, k, transverse, temperature, same):
    """Return intervals with all affine upper bounds on the cost."""
    if reward:
        # Preserve the entire joint singlet/triplet label distribution.
        cost, slope = ((ZERO, temperature*LOG3) if same else (temperature*LOG4, ZERO))
        yield ZERO, ONE, tuple((k*u+slope, k*b+cost) for u, b in lines(True))
        return
    # Preserve the mean triplet density only. The trial leg energy is
    # convex in the density, and the chords are upper bounds.
    nodes = [(t, k*(t*t-s*s)/2-transverse*s) for t, s in sea()]
    for (l, a), (r, b) in zip(nodes, nodes[1:]):
        slope = (b-a)/(r-l)
        fixed = a-l*slope+temperature*LOG4
        yield l, r, tuple((k*u+slope, k*v+fixed) for u, v in lines(False))


def solve(h, m, k, transverse, budget, temperature, reward=False, same=True):
    """Necessary one-dimensional inequalities, t in [0,1].

    A favorable test is required at every t above the returned ceiling.
    A negative or zero margin alone cannot prove a physical explanation.
    """
    h, m, k, transverse, budget, temperature = map(Q, (h, m, k, transverse, budget, temperature))
    if not (h > 0 and 0 <= m <= 1 and 0 <= transverse <= k and budget >= 0 and temperature >= 0):
        raise ValueError("invalid field, response or exchange budget")
    cap = m  # lower field-energy endpoint is usable whenever t >= m
    floor = None
    for left, right, bounds in _cells(reward, k, transverse, temperature, same):
        l, r = left, right
        for slope, intercept in bounds:
            # (h-slope)*t <= h*m + budget + intercept
            a, b = h-slope, h*m+budget+intercept
            if a > 0:
                r = min(r, b/a)
            elif a < 0:
                l = max(l, b/a)
            elif b < 0:
                l = ONE+1
        if l <= r:
            cap = max(cap, r)
        # The sharp strict threshold for this particular family of
        # tests is a minimum of a piecewise linear envelope on [1/2,1].
        if right < HALF:
            continue
        points = {max(left, HALF), right}
        for i, (a, b) in enumerate(bounds):
            for c, d in bounds[:i]:
                if a != c:
                    point = (d-b)/(a-c)
                    if max(left, HALF) <= point <= right:
                        points.add(point)
        for p in points:
            f = h*p-min(a*p+b for a, b in bounds)
            floor = f if floor is None else min(floor, f)
    threshold = (floor-budget)/h
    if (cap < HALF) != (m < threshold):
        raise ArithmeticError("primal and threshold calculations disagree")
    return cap, threshold, floor-h*m


def evaluate(h, m, k, transverse, budget, temperature, reward, same):
    t, threshold, debit = solve(h, m, k, transverse, budget, temperature, reward, same)
    return dict(triplet_upper=up(t, 10), singlet_lower=down(1-t, 10),
                entangled_rung_fraction_lower=down(max(ZERO, 1-2*t), 10),
                magnetization_strictly_below=down(threshold, 10),
                total_width_strictly_below_K=down(debit, 10),
                status="entangled rungs required" if t < HALF else "open")


def report(data, supplied=_MISSING):
    _keys(data, ("schema", "kind", "source", "assumptions", "reference_field_T",
                 "reference_temperature_upper_K", "target", "target_temperature_upper_K",
                 "g_lower", "magnetization_upper", "leg_norm_upper_K", "leg_transverse_lower_K",
                 "other_width_upper_K", "rung_energy", "geometry"))
    if (data["schema"] != "qr-plateau/1" or data["geometry"] != "bulk-even"
            or data["kind"] not in ("summary", "measurement", "design", "simulation")
            or data["rung_energy"] not in ("uniform", "arbitrary-label-function")
            or data["target"] not in ("isotherm", "zero-field")
            or not all(type(data[k]) is str and data[k].strip() for k in ("source", "assumptions"))):
        raise ValueError("specify the measurements, target and rung hypothesis")
    b, g, m, k, j, delta, temp = (number(data[key]) for key in (
        "reference_field_T", "g_lower", "magnetization_upper", "leg_norm_upper_K",
        "leg_transverse_lower_K", "other_width_upper_K", "reference_temperature_upper_K"))
    same = data["target"] == "isotherm"
    reward = data["rung_energy"] == "arbitrary-label-function"
    if b <= 0 or g <= 0 or temp < 0 or (reward and j != 0):
        raise ValueError("positive field and g required, use zero transverse floor for arbitrary labels")
    if same:
        if data["target_temperature_upper_K"] is not None:
            raise ValueError("an isotherm uses the same temperature throughout")
    else:
        t = number(data["target_temperature_upper_K"])
        if t < 0:
            raise ValueError("nonnegative target temperature required")
        temp = max(temp, t)
    answer = evaluate(b*g*MU, m, k, j, delta, temp, reward, same)
    out = dict(kind=data["kind"], assumptions=data["assumptions"], source=data["source"], rung_energy=data["rung_energy"],
               geometry=data["geometry"],
               target=("each lower nonnegative field at the reference temperature, plus the measured state" if same else
                       "zero field from zero through the target temperature ceiling"),
               reference_field_T=str(b), reference_energy_lower_K=down(b*g*MU, 12),
               exchange_proof=[dict(z=str(u), cost=str(v)) for u, v in lines(reward)],
               **answer, input_sha256=sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out, supplied):
        raise ValueError("plateau report mismatch")
    return out


def example():
    return dict(schema="qr-plateau/1", kind="summary", geometry="bulk-even",
                source="BPCB. Blosser et al., arXiv:2002.10168, Fig. 3(a) and Sec. III. Sensitivity test.",
                assumptions="Equilibrium bulk ladder. The reported low-field plateau is tested at 6.4 T "
                            "with a chosen three percent ceiling. Exchange and temperature limits "
                            "are hypotheses in docs/plateau.md. No confidence level is assigned.",
                reference_field_T="6.4", reference_temperature_upper_K=".12", g_lower="2.13",
                magnetization_upper=".03", leg_norm_upper_K="3.72", leg_transverse_lower_K="3.38",
                other_width_upper_K=".5", target="isotherm", target_temperature_upper_K=None,
                rung_energy="uniform")


def study():
    design = example()
    rows = []
    for group, flags in (
        ("uniform", {}),
        ("no transverse floor", dict(leg_transverse_lower_K="0")),
        ("arbitrary labels", dict(rung_energy="arbitrary-label-function", leg_transverse_lower_K="0"))):
        for d in ("0", ".1", ".5", "1", "1.5"):
            entry = dict(design, **flags, other_width_upper_K=d)
            r = report(entry)
            rows.append(dict(group=group, width_K=d, **{k: r[k] for k in
                ("triplet_upper", "entangled_rung_fraction_lower", "magnetization_strictly_below",
                 "total_width_strictly_below_K", "status")}))
    warming = []
    for t in ("0", ".12", ".25", ".50", ".75", "1", "1.5"):
        r = report(dict(design, target="zero-field", target_temperature_upper_K=t))
        warming.append(dict(temperature_K=t, fraction=r["entangled_rung_fraction_lower"], status=r["status"]))
    return dict(inputs=SOURCE, design=design, limits=rows, zero_field=warming)
