"""Endpoint exchanges, rounding, and the two error margins in Sections 4-7.

The end kernel is a limiting model. These checks do not establish convergence or
geometric estimates for actual zeros. Run with python3 -BSO ends.py.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import atan


def insist(test, case):
    if not test:
        raise ArithmeticError(case)


def end_audit():
    # Distances in integer ticks; kappa is the maximum joined gap.
    kappa = 12
    rnd = Random(681270)
    total_exchanges = total_rounds = 0
    for trial in range(90):
        points = sorted(rnd.sample(range(1, 201), rnd.randint(1, 32)))
        edges = [(u, v) for u, v in zip(points, points[1:]) if v-u <= kappa]
        tests = sorted({0, 201, *points, *(rnd.randint(1, 200) for _ in range(9))})
        w = {}
        for x in tests:
            # Difference mu_x-mu_0 plus all completed edges.
            coeffs = [(x, 1), (0, -1)]
            for u, v in edges:
                if v <= x:
                    coeffs.extend([(u, 1), (v, -1)])
            w[x] = coeffs
        for x, y in product(tests, repeat=2):
            direct = sum(i*j*min(u,v) for u,i in w[x] for v,j in w[y])
            flip = sum(i*min(u,y) for u,i in w[x])
            t = min(x,y)
            target = t - sum(max(0, min(v,t)-u) for u,v in edges)
            insist(0 <= direct-target <= kappa, ("cross", x, y, direct, target))
            insist(0 <= flip-target <= kappa, ("flip", x, y, flip, target))
            total_exchanges += 1

        # Random legal loads of both parities, measured in ticks of 1/101.
        # A boundary forces zero cumulative error but leaves the primitive intact.
        for rep in range(15):
            unit = 101
            primitive = prev = 0
            loads, errors = [], []
            for idx, u in enumerate(points):
                v = points[idx+1] if idx+1 < len(points) else 1000
                par = rnd.randrange(2)
                if v-u <= kappa:
                    load = rnd.randint(-10000, 10000)
                    residue = (prev + unit*par - load) % (2*unit)
                    cum = residue - 2*unit if primitive > 0 and residue else residue
                else:
                    load = prev + unit*(par + 2*rnd.randint(-30, 30))
                    cum = 0
                delta = cum - prev
                insist((load+delta)% (2*unit) == unit*par, "parity")
                insist(abs(delta) <= 4*unit, "local transfer")
                primitive += cum*(v-u)
                insist(abs(primitive) <= 2*unit*kappa, "primitive")
                prev = cum
                loads.append(load)
                errors.append(delta)
            insist(sum(errors)==0, "total")
            # Check the log kernel by direct summation independently of the primitive.
            for x in range(202):
                change = sum(-de*min(t,x) for t,de in zip(points, errors))
                insist(abs(change) <= 2*unit*kappa, ("end rounding", x, change))
                total_rounds += 1
    print("PASS", total_exchanges, "end cross and flip comparisons,", total_rounds,
          "end rounding comparisons")


def bounds():
    # All values here are in units of a, relative to baseline +/-1 or range 2.
    # The small quantity e=1/100 absorbs errors more loosely than in the proof.
    e = F(1,100)
    eps = F(1,1000)
    cap_error = e  # aggregate excess over one in W_i + exchange errors
    gmax = F(5)+cap_error
    insist(gmax/(1-eps)<6, "high gain")
    insist(2*gmax<11, "high covered length")
    insist(20-11>8, "high uncovered length")
    # Same-side conflict allowing e each in W_i, W_j, pair and A.
    conflict = 2*e - 2*(8-e) + e + 12*eps
    insist(conflict < -10, "high conflict")
    # Orient U >= W. If a flip is needed, U > 1 - 1.5a.
    insist(3+e < F(31,10), "lower maximizer is high")
    high_shift = e - 2*(8-e) + e
    other_shift = -5 + 2*e + e
    upper = max(high_shift, other_shift)
    # (G_j/2-G_u)_+ - eps G_j >= -2 eps G_u by the two linear pieces.
    # Lower loss for a deep j, counting two W errors, the pair and flip errors.
    deep_loss = F(3,2) + 3*eps*6 + 4*e
    insist(deep_loss < F(17,10), "deep lower")
    # Shallow W_j+h_j <= .501, much better even at a <= .001.
    insist(F(501,1000) + (F(3,2)+eps*6+3*e)*F(1,1000) < 1, "shallow lower")
    range_loss = max(-3, upper+max(deep_loss,e))+2*e
    insist(range_loss < F(-29,10), "range before ends")
    insist(range_loss + 12*e < -2, "range after ends and implementation")
    print("PASS exact envelope checks, excess over 2 before ends at most", range_loss,
          "in units of a")


def vertical():
    # Coherent first vertical moments can cost a constant per scale off the axis.
    # This sum is a diagnostic for the absolute bound, not an example of zeros.
    y = 1/64
    for exponent in range(11, 18):
        step = 2.0**(-exponent)
        total = sum(y*step/(y*y+(j*step)**2) for j in range(-2**exponent, 2**exponent))
        insist(abs(total - 2*atan(1/y)) < 1e-5, ("vertical", step, total))
    print("PASS first vertical derivative sum remains order one as mesh refines")


if __name__ == "__main__":
    end_audit()
    bounds()
    vertical()
