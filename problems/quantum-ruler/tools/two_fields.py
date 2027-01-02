"""Bound rung entanglement without exchange fits. See paper/plateau.tex.

Run from the repository root with python3 -m tools.two_fields.
The two data sources and their distinct hypotheses must not be combined.
No optimization, exchange constants or floating point arithmetic are used.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path

from quantum_ruler.entropy_paths import _log, TWO
from quantum_ruler.geometry import down, up
from quantum_ruler.plateau import _sine, LOG4, MU
from quantum_ruler.plateau_ring import lines
from quantum_ruler.spectra import read_json

HERE = Path(__file__).resolve().parent
TRIALS = (
    ("-.749069", ".630792", ".246206"),
    ("-.655000", ".492508", ".281434"),
    ("-.518225", ".339060", ".253776"),
    ("-.464424", ".266778", ".202521"),
)


def entropy(x):
    """Upper bound on binary entropy in natural units."""
    if not 0 <= x <= 1:
        raise ValueError("probability out of range")
    return sum((-p*_log(p)[0] for p in (x, 1-x) if p), Q(0))


def bounds(t, M):
    """Every split crossing all rungs. Densities per rung in the bulk."""
    high = entropy((1-M)/2)/TWO[0]
    low = max(Q(0), 1-entropy(t)/TWO[0]) if t < Q(1, 2) else Q(0)
    return dict(triplet_upper=up(t, 9),
                entangled_rung_fraction_lower=down(max(0, 1-2*t), 9),
                low_relative_entropy_bits_lower=down(low, 9),
                high_relative_entropy_bits_upper=up(high, 9),
                decrease_bits_lower=down(low-high, 9))


@lru_cache(maxsize=1)
def supports():
    # The 12-site ring is used on each leg at z=0. All other
    # values use the six-rung reflection proof in Section 3.
    from tools.chain_bounds import power
    if (power(12, (Q(1),)*12, steps=100)[1]-3)/6 > Q(".899"):
        raise ArithmeticError("leg ring bound failed")
    return ((Q(0), Q(".899")),) + lines(False)


def rung(v):
    s = _sine(v)
    return (v*v-s*s)/2-s, v, v


def legs(v):
    s = _sine((1-v)/2)
    return v*v/2-2*s*s-2*s, (3+v*v)/4, v


def proof(C, strips, last, M):
    """Each entry gives a trial (a,q,v) and a lower bound r on P/X.

    A positive affine gap at both ends excludes the entire closed strip.
    The last test needs a positive gap at the last knot, then uses only
    the slope. This is sufficient, not an impossibility test on failure.
    """
    if C <= 0:
        raise ValueError("positive exchange coefficient required")
    knots = supports()
    def cost(z):
        for (l, a), (h, b) in zip(knots, knots[1:]):
            if l <= z <= h:
                return a+(b-a)*(z-l)/(h-l)
        raise ValueError("outside exchange supports")
    start, gaps = Q(0), []
    final_knot = strips[-1][0]
    for stop, ((a, q, _), r) in [*strips, (final_knot, last)]:
        if r <= 0 or stop < start or any(start < z < stop for z, _ in knots):
            raise ValueError("positive comparison and a single affine segment required")
        gap = min((C+z)*r-a-z*q-cost(z) for z in (start, stop))
        gaps.append(down(gap, 9))
        start = stop
    answer = dict(C_lower=down(C, 9), gap_floors=gaps)
    if any(Q(g) <= 0 for g in gaps):
        return dict(answer, status="open")
    ceiling = min(Q(1), last[0][1]-last[1])
    if ceiling < 0:
        raise ArithmeticError("inconsistent constraints")
    return dict(answer, status="conditional", R_strictly_above_J_times=down(start),
                **bounds(ceiling, M))


def ground(ratio=".481"):
    """Use a lower bound on the ideal zero-temperature plateau ratio."""
    p = Q(ratio)
    if not 0 < p <= 1:
        raise ValueError("plateau ratio must be in (0,1]")
    def line(trial):
        return trial, p*trial[2]
    A, B, C, D = map(line, (legs(Q(".35")), rung(Q(".52")),
                            rung(Q(".42")), rung(Q(".30"))))
    return proof(Q(2), [(Q(".5"), A), (Q(".678"), A), (Q(1), B),
                        (Q("1.5"), C), (Q(2), C)], D, Q(1))


def certify(record):
    """Upper bounds on (leg energy, triplet fraction, minus magnetization).

    For the two-step unital channel F and any Hermitian potential Y,
    the stationary expectation of G equals that of G + F(Y) - Y.
    """
    import numpy as np
    from quantum_ruler.trial import Emitter, eye, gersh, observables
    scale, pot = record["scale"], record["potential_scale"]
    if any(type(x) is not int or x <= 0 for x in (scale, pot)):
        raise ValueError("positive integer scales required")
    a, b = (Emitter(t, scale) for t in record["emitters"])
    d, u = a.d, a.denom
    (leg, rung_energy), den = observables(a, b)
    minus_m = np.diag([-1, 0, 0, 1]).astype(object)
    spin = u**2*a.apply(eye(d), minus_m)+u*a.apply(b.apply(eye(d), minus_m))
    values = [2*leg, 2*rung_energy+3*den*eye(d)//4, 8*spin]
    for g, raw in zip(values, record["potentials"], strict=True):
        y = np.array(raw, dtype=object)
        if y.shape != (d, d) or not all(type(x) is int for x in y.flat) or not np.array_equal(y, y.T):
            raise ValueError("invalid Hermitian integer potential")
        res = g*pot+16*u*a.apply(b.apply(y))-den*y
        yield Q(gersh(res), den*pot)


@lru_cache(maxsize=1)
def trials():
    records = read_json(HERE/"field_trials.json")
    rounded = tuple(tuple(map(Q, row)) for row in TRIALS)
    for rec, (a, q, v) in zip(records, rounded, strict=True):
        if any(x > y for x, y in zip(certify(rec), (a, q, -v), strict=True)):
            raise ArithmeticError("uncertified field trial")
    return rounded


def thermal(B="6.4", H="14.1", m=".03", M=".94", T=".12", g="2", D=".04"):
    """Sufficient test with fixed trials. B and H in tesla, T and D in kelvin."""
    B, H, m, M, T, g, D = map(Q, (B, H, m, M, T, g, D))
    u = Q(".8")
    if not (0 < B < H and 0 <= m < M <= 1 and T >= 0 and g > 0 and D >= 0):
        raise ValueError("check field, magnetization, temperature, g and width limits")
    if M <= u:
        return dict(status="open", reason="high response does not exceed the trial")
    a_high = rung(u)[0]
    C = (Q(".5")-2*(1-M)-a_high)/(M-u)
    if a_high+Q("1.5") < 2*u:
        raise ArithmeticError("monotonicity check failed")
    if C <= 0:
        return dict(status="open", reason="high-field coefficient is nonpositive")
    chi = MU*g
    X = chi*H+(D+2*T*entropy((1-M)/2))/(M-u)
    def line(trial):
        return trial, (chi*B*(trial[2]-m)-T*LOG4-D)/X
    A, B1, C1, D1 = trials()
    mix = tuple((2*x+3*y)/5 for x, y in zip(C1, D1))
    rows = [line(t) for t in (A, B1, C1, mix)]
    if min(r for _, r in rows) <= 0:
        return dict(status="open", reason="insufficient low-field comparison")
    strips = list(zip((Q(".5"), Q(1), Q("1.5")), rows[:3]))
    return proof(C, strips, rows[3], M)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    defaults = dict(B="6.4", H="14.1", m=".03", M=".94", T=".12", g="2", D=".04")
    for key, meaning in zip(defaults, ("low field floor (T)", "high field ceiling (T)",
            "low magnetization cap", "high magnetization floor", "temperature cap (K)",
            "common g floor", "residual width cap (K/rung)")):
        parser.add_argument("--"+key, default=defaults[key], help=meaning, metavar=defaults[key])
    parser.add_argument("--ratio", default=".481", help="ideal plateau ratio floor, default .481")
    args = vars(parser.parse_args())
    p = args.pop("ratio")
    try:
        report = dict(
            scope="Uniform AF Heisenberg ladder. Conditional bounds, no specimen inference.",
            critical_fields=dict(source="https://arxiv.org/pdf/0804.2639#page=2",
                field_T=["6.703 +/- .008", "13.888 +/- .006"],
                isolated_fit_T=["6.763", "13.828"],
                endpoint_box_ratio_floor=down(Q("6.695")/Q("13.894"), 9),
                isolated_fit_ratio_floor=down(Q("6.763")/Q("13.828"), 9),
                note="40 mK, 9 degrees from b. Neither ratio is a hard zero-temperature bound."),
            ideal=dict(assumed_ratio_floor=p, **ground(p)),
            finite=dict(motivation="https://arxiv.org/pdf/2002.10168#page=3",
                        design_limits=args, **thermal(**args)))
    except (ValueError, ZeroDivisionError) as e:
        parser.error(str(e))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
