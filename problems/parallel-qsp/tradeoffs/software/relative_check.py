"""Check relative error at every point, including zeros of the input.

In the algebraic certificate a row of root indices specifies the true
roots, not their centers. A separate optional dyadic implementation
must prove its own exact polynomial multiple of the same target.
"""
import argparse
from fractions import Fraction as Q
from math import prod, isqrt
from pathlib import Path
from check import (load, insist, nat, polynomial, root_list, target, enclosure, plus,
                   multiply, individual, rational, cosine_bound, evaluate)


def dyadic(seq, q):
    p = polynomial(seq, q)
    insist(all(not (v.denominator & (v.denominator-1)) for v in p), "not dyadic")
    return p


def interval(h, marker, tol):
    if marker is None:
        e = cosine_bound(plus(h, [-1]))
        return 1-e, 1+e
    if marker == "bernstein":
        from cover_check import nonnegative
        insist(nonnegative(plus(h, [tol-1])) and
               nonnegative(plus([-x for x in h], [1+tol])), "range on I")
        return 1-tol, 1+tol
    if isinstance(marker, dict):
        # Exact shape of the two-site adjustment. In particular H(1)
        # attains the lower endpoint, a fact used in the optimality test.
        d = nat(marker["tilt"], 1)
        insist(2*d == len(h)-1, "tilt degree")
        _, _, t = target(dict(k=1, q=d, coefficients=[0]*d+[1], basis="chebyshev"))
        p = plus(t, [-1])
        g = rational(marker["gamma"])
        insist(0 < g <= tol/2, "tilt parameter")
        insist(h == plus([1-tol], [g*x for x in multiply(p, p)]), "tilt identity")
        return 1-tol, 1-tol+4*g
    # A range tighter than the coefficient sum for the renormalized cycle.
    t, n = marker
    insist(2*nat(t, 1)*nat(n, 2) == len(h)-1, "cycle degree")
    _, _, p = target(dict(k=1, q=t, coefficients=[0]*t+[1], basis="chebyshev"))
    v = [1]
    for _ in range(n):
        v = multiply(v, p)
    tau = tol/3
    w = plus([1], [-tau*x for x in v])
    c = (1-tol)/(1-tau)**2
    insist(h == [c*x for x in multiply(w, w)], "cycle identity")
    return 1-tol, c*(1+tau)**2


def compiled(a, k, q, tol, entry, ideal, bounds):
    mat = entry["factors"]
    insist(len(mat) == k, "compiled count")
    multiplier = rational(entry["multiplier"])
    insist(multiplier > 0, "negative scale")
    actual = [multiplier]
    cost_lo = cost_hi = multiplier
    for block in mat:
        r = dyadic(block["real"], q)
        i = dyadic(block["imag"], q)
        unit = plus(multiply(r, r), multiply(i, i))
        lo, hi = enclosure(unit, block["witness"])
        insist(hi <= 1, "scaled factor not bounded")
        cost_lo *= lo
        cost_hi *= hi
        actual = multiply(actual, unit)
    h = polynomial(entry["quotient"], 2*k*q+1-len(a))
    goal = multiply(h, a)
    insist(actual == goal, "compiled identity including zero orders")
    dilation = rational(entry["dilation"])
    insist(dilation > 0, "positive dilation")
    residual = cosine_bound(plus(h, [-dilation*x for x in ideal]))
    lower, upper = bounds
    error = min(cosine_bound(plus(h, [-1])),
                max(1-dilation*lower, dilation*upper-1)+residual)
    insist(error <= tol, "compiled relative error")
    return multiplier, error, (cost_lo, cost_hi)


def sqrt_interval(x):
    unit = 1 << 128
    n = isqrt((x.numerator*unit*unit)//x.denominator)
    return Q(n, unit), Q(n+1, unit)


def quartic(a, k, q, tol, base, entry):
    """Sufficient test from the opposite-endpoint corollary in the paper.

    This is an analytic certificate, independent of candidate names,
    scores and the floating-point search. It applies to just two slots.
    """
    n = q-1
    if k != 2 or n < 3 or len(a) != 4*n+1 or not 0 < tol <= Q(1, 100):
        return None
    beta = (2-a[-2]/a[-1])/(4*n-2)
    if not 0 < beta < 1:
        return None
    p = [Q(1, 4), Q(1, 2), Q(1, 4)]
    for _ in range(4*n-2):
        p = multiply(p, [-beta/(1-beta), 1/(1-beta)])
    h = polynomial(entry["quotient"])
    if a != p or h != [1+tol, 0, -8*tol, 0, 8*tol]:
        return None
    r = (1+beta)/(1-beta)

    def left(z):
        return r**z*(z-1)**(z-1)/((1+r)*z**z)

    m, M = sqrt_interval(1+tol)
    g, G = sqrt_interval(8*tol)
    v = sqrt_interval(8*tol+2*m*g)[0]
    V = sqrt_interval(8*tol+2*M*G)[1]
    c, C, b = m+g-V, M+G-v, M+G+V
    if (c <= 0 or left(2*n) > 1 or r*r*C*C > 1-tol or
            left(n)**2*b > c or r**(2*n)*c < b):
        return None
    extra = root_list(h, entry["extra"])
    # The base has one negative object and all others positive. Identify
    # that single object separately from the two conjugate pairs of H.
    if any(abs(x) <= radius for x, _, radius in base+extra):
        return None
    for row in entry["bins"]:
        added = [i-len(base) for i in row if i >= len(base)]
        special = sum(i < len(base) and base[i][0] < 0 for i in row)
        if len(added) != 1 or (extra[added[0]][0] > 0) != bool(special):
            return None
        from cover_check import endpoint
        if endpoint(base+extra, row) != (1 if special else -1):
            return None
    return r**(2*n)*c**2, r**(2*n)*C**2


def verify(inp, proof):
    insist(proof["format"] == "relative-1", "format")
    k, q, a = target(inp)
    tol = rational(inp["relative_error"])
    insist(0 <= tol < 1, "relative tolerance")
    meta = proof["target"]
    insist((k, q, a, tol) == (nat(meta["k"], 1), nat(meta["q"], 1),
                               polynomial(meta["power"]), rational(meta["tol"])),
           "target mismatch")
    base = root_list(a, proof["target_roots"])
    norm = enclosure(a, proof["norm"])
    insist(norm[0] > 0, "zero input norm")
    scores = {}
    errors, exact, bounds = {}, {}, {}
    for key, entry in proof["trials"].items():
        h = polynomial(entry["quotient"], 2*k*q+1-len(a))
        h0, h1 = bounds[key] = interval(h, entry.get("form"), tol)
        err = max(1-h0, h1-1)
        insist(err <= tol, "quotient error")
        extra = root_list(h, entry["extra"])
        if entry.get("form") == "bernstein":
            ideal = [1-tol]
            for pair, (x, y, radius) in zip(entry["slopes"], extra, strict=True):
                p, t = map(rational, pair)
                d = p*p+t*t
                insist(d > 0 and t >= 0 and
                       all(v.denominator & (v.denominator-1) == 0 for v in (p, t)),
                       "invalid dyadic slope")
                insist((1-p/d-x)**2+(t/d-y)**2 <= radius**2, "slope center")
                ideal = multiply(ideal, [1-2*p+d, 2*p-2*d, d])
            insist(ideal == h, "slope product")
        pts = base+extra
        rows = entry["bins"]
        insist(len(rows) == k and all(len(row) <= q for row in rows), "factor capacity")
        insist(sorted(nat(i) for row in rows for i in row) == list(range(len(pts))),
               "object coverage")
        costs = [individual(pts, row, witness) for row, witness
                 in zip(rows, entry["witnesses"], strict=True)]
        scores[key] = tuple(a[-1]*h[-1]*prod(item[t] for item in costs) for t in (0, 1))
        exact[key] = False
        if evaluate(h, 1) == 1-tol:
            from cover_check import endpoint
            if all(endpoint(pts, row) == 1 for row in rows):
                value = (1-tol)*evaluate(a, 1)
                insist(0 < value and scores[key][0] <= value <= scores[key][1], "peak mismatch")
                scores[key] = value, value
                exact[key] = True
        errors[key] = err
    best = proof["choice"]
    lo, hi = scores[best]
    insist(hi == min(p[1] for p in scores.values()), "selection")
    result = dict(algebraic=(lo, hi), norm=norm, relative_error=errors[best],
                  choice=best, trials=scores, optimal=exact[best])
    result["reason"] = "shared endpoint" if exact[best] else "upper bound only"
    # On saturation with one exceptional real object all allocations
    # give the same cost. Relative error locks every input multiplicity.
    if len(base) == k*q and polynomial(proof["trials"][best]["quotient"]) == [1-tol]:
        counts = {}
        for part in proof["target_roots"]:
            f = part["f"]
            if len(f) != 2 or abs(f[0]) > f[1]:
                break
            x = Q(-f[0], f[1])
            counts[x] = counts.get(x, 0)+part["multiplicity"]//2
        else:
            if len(counts) == 1 or (len(counts) == 2 and min(counts.values()) == 1):
                result.update(optimal=True, reason="forced factors")
    bound = quartic(a, k, q, tol, base, proof["trials"][best])
    if bound is not None:
        section = max(lo, bound[0]), min(hi, bound[1])
        insist(section[0] <= section[1], "quartic cost disagrees")
        result.update(algebraic=section, optimal=True, reason="opposite endpoints")
    if "compiled" in proof:
        ideal = polynomial(proof["trials"][best]["quotient"])
        scale, err, cost = compiled(a, k, q, tol, proof["compiled"], ideal, bounds[best])
        result.update(multiplier=scale, compiled_error=err, scaled_cost=cost)
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("proof", type=Path)
    ap.add_argument("--dyadic", action="store_true", help="require a dyadic realization")
    args = ap.parse_args()
    r = verify(load(args.input), load(args.proof))
    for name, (lo, hi) in r["trials"].items():
        print(name, "raw squared cost <=", float(hi))
    print("winner", r["choice"], "relative error <=", float(r["relative_error"]),
          "optimal", r["optimal"], r["reason"])
    if "multiplier" in r:
        print("dyadic multiplier", float(r["multiplier"]), "relative error <=",
              float(r["compiled_error"]), "scaled cost squared <=", float(r["scaled_cost"][1]))
    else:
        insist(not args.dyadic, "dyadic certificate required")
        print("algebraic factors only")
