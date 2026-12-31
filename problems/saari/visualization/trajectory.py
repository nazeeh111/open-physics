#!/usr/bin/env python3
"""Certified samples for a changing tetrahedron. Python's standard library suffices.

Reuses the outward integer arithmetic and the independently justified root test.
Apart from display rounding, no step of the certificate uses floating point.
"""
from fractions import Fraction
from pathlib import Path
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
JET = HERE.parent / "checks" / "jets"
sys.path.insert(0, str(JET))
from check import (Box, SCALE, PAIRS, require, initial, isolate, check_coefficients,
                   centered_square, diff, dot, expand, add, times)

# Use a grid that includes t=1, t=2 and has exact decimal endpoints.
STEPS = 80
DEGREE = 38
H = Box.enclose(Fraction(2, STEPS))
SPAN = Box(0, H.hi)


def advance_and_prove(m, p, v, u_initial, index):
    tube = [[x.widen((H*H).hi) for x in row] for row in add(p, times(v, SPAN))]
    acc = times(expand(m, tube, v, 0)[0][2], 2)
    require(all(x.magnitude() < 2*SCALE for a in acc for x in a), "invalid enclosure")
    for i, j in PAIRS:
        d = diff(tube[i], tube[j])
        require(dot(d, d).lo > SCALE, "possible small distance")
    speeds = add(v, times(acc, SPAN))
    # The derivative of I''/2 is U'. Its value at zero is fixed by virial.
    # Hence I'' = 2(U-U_initial). Taylor-expand this *difference*, evaluating
    # its final coefficient at an intermediate point in the whole tube.
    data, u = expand(m, p, v, DEGREE-1)
    rem, ur = expand(m, tube, speeds, DEGREE)
    w = ur[DEGREE]
    for k in reversed(range(18 if index == 0 else 0, DEGREE)):
        ck = u[k] if k else u[k] - u_initial
        w = ck + w*SPAN
    # At step zero the exact root makes U_1 ... U_17 vanish, so w
    # encloses (U(t)-U(0))/t^18. Else w encloses the unscaled difference.
    require(w.lo > 0, f"strict positivity not proved at step {index}, lower {w.lo}/{SCALE}")
    q = rem[DEGREE+1]
    vel = times(rem[DEGREE+2], DEGREE+2)
    for k in reversed(range(DEGREE+1)):
        q = add(data[k], times(q, H))
        vel = add(times(data[k+1], k+1), times(vel, H))
    return q, vel


def recenter(mass, vectors):
    cm = tuple(dot(mass, xs)/sum(mass) for xs in zip(*vectors))
    return [diff(x, cm) for x in vectors]


def rounded(x, rel=False):
    value = float(x.midpoint())
    numerator = Fraction.from_float(value)*SCALE
    # Bound the actual conversion error from the extreme interval endpoints,
    # including uncertainty in the initial root and all Taylor truncations.
    distance = max(abs(numerator-x.hi), abs(numerator-x.lo))
    require(distance * (10**8 if rel else 10**13)
            <= (x.lo if rel else SCALE), "insufficient display precision")
    return value


def sample(m, p, v, start, i):
    delta = centered_square(m, p) - start
    if i == 0:
        require(delta.lo <= 0 <= delta.hi, "initial subtraction")
    elif i == STEPS//2:
        require(Fraction(1, 10**15)*SCALE < delta.lo <= delta.hi <
                Fraction(3, 10**15)*SCALE, "time one")
    elif i == STEPS:
        require(Fraction(112207, 10**14)*SCALE < delta.lo <= delta.hi <
                Fraction(112211, 10**14)*SCALE, "time two")
    return {"q": [[rounded(x) for x in row] for row in recenter(m, p)],
            "v": [[rounded(x) for x in row] for row in recenter(m, v)],
            "delta": rounded(delta, True) if i else 0}


def certify():
    roots = json.loads((JET / "roots.json").read_text())
    params = isolate([Box.enclose(s) for s in roots["increasing"]])
    check_coefficients(params, ("2.09700975e-15", "2.09700977e-15"))
    m, p, v = initial(params)
    start = centered_square(m, p)
    u0 = expand(m, p, v, 0)[1][0]
    frames = [sample(m, p, v, start, 0)]
    for i in range(STEPS):
        p, v = advance_and_prove(m, p, v, u0, i)
        entry = sample(m, p, v, start, i+1)
        frames.append(entry)
        if i+1 in [1, 10, STEPS//2, STEPS]:
            print(f"t={(i+1)*2/STEPS:g}, inertia change approx {entry['delta']:.12g}", flush=True)
    print("Proved U(t)>U(0), I''(t)>0, I'(t)>0 and I(t)>I(0) throughout 0<t<=2.")
    return {"mass": list(map(rounded, m)), "inertia": rounded(start),
            "dt": float(H.midpoint()), "frames": frames}


def render(data):
    source = (HERE / "viewer.html.in").read_text()
    require(source.count("/*DATA*/") == 1, "unexpected template")
    return source.replace("/*DATA*/", json.dumps(data, separators=(",", ":")))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="regenerate the standalone viewer")
    parser.add_argument("--certificate-only", action="store_true")
    args = parser.parse_args()
    data = certify()
    if args.certificate_only:
        return
    page = render(data)
    out = HERE / "index.html"
    if args.write:
        out.write_text(page)
    require(page == out.read_text(), "stale or edited viewer")
    print("Matched the embedded trajectory to all 81 certified samples.")


if __name__ == "__main__":
    main()
