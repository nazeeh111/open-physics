#!/usr/bin/env python3
"""Two-bin proposals in angular coordinates, certified as feasible splits only."""
import argparse
from pathlib import Path
import cmath
from collections import defaultdict
from fractions import Fraction as Q
from math import floor, frexp, pi, isfinite

from algebra import isolate
from construct import nullvector
from norms import Domain
from solve import save
from verify import check, coefficients, read, require


def cell_signs(points):
    """Gaussian rational moments of the supplied binary64 coordinates."""
    unmatched, fixed = {}, {}
    for i, a in points.items():
        if a in unmatched:
            fixed[unmatched.pop(a)] = 1
            fixed[i] = -1
        else:
            unmatched[a] = i
    free = list(unmatched.values())
    m = len(free)
    value = {j: Q(0) for j in free}
    cols = {j: [1] for j in free}
    for i in free:
        x, y = Q(points[i].real), Q(points[i].imag)
        a, b = 1, 0
        for _ in range(m//2):
            a, b = a*x-b*y, b*x+a*y
            cols[i].extend((a, b))
    for degree in range(m//2, -1, -1):
        dim = 2*degree+1
        while len(free) > dim:
            group = free[:dim+1]
            vector = nullvector([cols[j][:dim] for j in group])
            scale = min(((1 if u > 0 else -1)-value[i])/u
                        for i, u in zip(group, vector) if u)
            for i, u in zip(group, vector):
                value[i] += scale*u
            free = [i for i in free if abs(value[i]) != 1]
    if free:
        value[free[0]] = 1
    fixed.update((i, int(v)) for i, v in value.items())
    return fixed


def far_signs(points):
    cells = defaultdict(dict)
    for i, a in points.items():
        delta = 1-abs(a)
        if not 0 < delta <= 1:
            raise ValueError("unresolved distance to circle")
        k = frexp(delta)[1]-1
        step = 2.0**(k-4)
        cells[k, floor(a.real/step), floor(a.imag/step)][i] = a
    result = {}
    for key in sorted(cells):
        group = cell_signs(cells[key])
        factor = -1 if sum(result.values()) else 1
        result.update({i: factor*s for i, s in group.items()})
    return result


def walk(angles, target, end, subdivisions=8):
    """Follow the prescribed cumulative count. Midpoints approximate its integral."""
    if abs(end) > len(angles) or (len(angles)-end) % 2 or subdivisions < 1:
        raise ValueError("infeasible walk parameters")
    count, last, residual = 0, 0.0, 0.0
    signs = []
    for i, angle in enumerate(angles):
        step = (angle-last)/subdivisions
        residual += (angle-last)*count-step*sum(
            target(last+(j+.5)*step) for j in range(subdivisions))
        need, left = end-count, len(angles)-i
        preferred = -1 if residual > 0 else 1
        if abs(need) == left:
            preferred = 1 if need > 0 else -1
        elif abs(count+preferred-target(angle)) > 2.5:
            preferred = -preferred
        count += preferred
        signs.append(preferred)
        last = angle
    return signs


def proposed(z, cutoff=None):
    """Return signed assignments. Optional cutoff is in the imaginary angle."""
    angles = [cmath.acos(v) for v in z]
    if any(not isfinite(abs(w)) for w in angles):
        raise ValueError("angular coordinates must be finite")
    n = len(z)
    order = sorted(range(n), key=lambda j: (angles[j].real, j))
    out = {}
    if cutoff is None and n % 2 == 0:
        integral = 0.0
        for a, b in zip(order[::2], order[1::2]):
            sign = -1 if integral > 0 else 1
            out[a], out[b] = sign, -sign
            integral += sign*(angles[b].real-angles[a].real)
    elif cutoff is None:
        count, last, integral = 0, 0.0, 0.0
        for i in order:
            t = angles[i].real
            integral += count*(t-last)-(t*t-last*last)/(2*pi)
            preferred = -1 if integral > 0 else 1
            if i == order[-1]:
                preferred = 1-count
            elif count+preferred not in (-1, 0, 1, 2):
                preferred *= -1
            out[i] = preferred
            count += preferred
            last = t
    else:
        if not isfinite(cutoff) or cutoff <= 0:
            raise ValueError("positive cutoff required")
        points = {i: cmath.exp(complex(-abs(w.imag), w.real))
                  for i, w in enumerate(angles)
                  if abs(w.imag) > cutoff}
        out.update(far_signs(points))
        near = [i for i in order if i not in points]
        end = n % 2-sum(out.values())

        def target(s):
            t = cmath.exp(1j*s)
            return (end*s + sum(out[i]*(cmath.phase(1-t*a)+cmath.phase(1-t*a.conjugate()))
                                for i, a in points.items()))/pi

        signs = walk([angles[i].real for i in near], target, end, max(1, len(near)))
        out.update(zip(near, signs))
    bins = [[i for i in range(n) if out[i] == value] for value in (1, -1)]
    require(sorted(bins[0]+bins[1]) == list(range(n)) and len(bins[0]) == (n+1)//2,
            "invalid signed allocation")
    return bins


def certify(poly, roots, accuracy=32, cutoff=None):
    """Append no optimization proof. Reuse the independent feasibility checker."""
    data = Domain(roots, accuracy)
    bins = proposed([complex(x/data.B, y/data.B) for x, y in data.z], cutoff)
    job = dict(k=2, accuracy=accuracy, gap=1, best=data.witness(bins),
               whole=data.norm(tuple(range(data.n))).report(),
               order=list(range(data.n)), cuts=[], nodes=0, actions=[], baselines={})
    result = dict(format="pqsp-1", polynomial=list(map(str, poly)), roots=roots, job=job)
    return result, check(result, poly, 2)["achieved_squared"]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", help="JSON coefficients from the constant term upwards")
    ap.add_argument("output", help="feasibility certificate for verify.py")
    ap.add_argument("--cutoff", type=float)
    ap.add_argument("--bits", type=int, default=128)
    ap.add_argument("--accuracy", type=int, default=32)
    args = ap.parse_args()
    if Path(args.output).exists() or Path(args.input).resolve() == Path(args.output).resolve():
        ap.error("choose a fresh output file distinct from the input")
    p = coefficients(read(args.input))
    result, interval = certify(p, isolate(p, args.bits), args.accuracy, args.cutoff)
    save(result, args.output)
    require(check(read(args.output), p, 2)["achieved_squared"] == interval, "readback")
    print("K^2 in", interval)


if __name__ == "__main__":
    main()
