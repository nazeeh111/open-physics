"""Single-product search with exact root and continuous-domain evidence."""
from functools import lru_cache
from itertools import combinations
from math import comb, prod
from poly import (Q, add, sub, mul, power, product, norm, trim, require, scale,
                  upward, to_cheb, from_cheb, T)
import roots
import assign
from compare import cheng


def perturb(a, k, q, tolerance, mode):
    """Use a reserved part of the allowed absolute bias for spectral coverage.

    The mesh version adds an independently certified, rounded real reciprocal
    perturbation. Its numerical signs do not enter the identity guarantee.
    """
    import cmath
    from math import pi, cos, exp
    if mode == "exact":
        return a
    d = 2*k*q
    require(tolerance > 0, "perturbation needs positive tolerance")
    alpha = tolerance/4
    out = add(a, scale(add([2], T(d)), alpha))
    if mode == "carrier":
        return out
    require(mode == "mesh", "perturbation mode")
    # At small degrees the asymptotic spacing constants do not fit. This
    # finite proposal uses a denser grid and is always checked a posteriori.
    m = max(1, d//8)
    r = exp(-3/d)
    coeffs = to_cheb(out)
    signs = []
    for l in range(m):
        z = r*cmath.exp(2j*pi*l/m)
        value = sum(float(c)*(z**(d+j)+z**(d-j))/2 for j, c in enumerate(coeffs))
        signs.append(1 if value.real >= 0 else -1)
    perturbation = [0]*(d+1)
    for j in range(2*m-1):
        count = min(j+1, 2*m-1-j)
        h = sum(s*cos(2*pi*l*j/m) for l, s in enumerate(signs))*count/(m*m*r**j)
        perturbation[d-j] = Q(round(h*2**28), 2**28)
    size = max(Q(1), sum(map(abs, perturbation)))
    return add(out, scale(from_cheb(perturbation), alpha/(2*size)))


def block(pts, ids, bits):
    """Central product and a rigorous, rootwise perturbation radius."""
    centers, den = [], 1
    perturbed = exact = 1
    for i in ids:
        x, y, r = pts[i]
        b = max(x.denominator, y.denominator, r.denominator)  # dyadic disks
        x, y, r = int(x*b), int(y*b), int(r*b)
        centers.append([x*x+y*y, -2*x*b, b*b])
        maximum = (b+abs(x))**2+y*y
        den *= b*b
        exact *= maximum
        perturbed *= maximum+r*(2*(b+abs(x)+abs(y))+r)
    error = Q(perturbed-exact, den)
    low, high, where, tree = norm([Q(x, den) for x in product(centers)], bits)
    return max(Q(0), low-error), high+error, [where, tree]


def partitions(n, k, q):
    """One unlabelled partition for every feasible size and assignment."""
    def rec(left, slots):
        if not left:
            yield ((),)*slots
            return
        if slots == 1:
            if len(left) <= q:
                yield (left,)
            return
        for size in range(max(1, len(left)-(slots-1)*q), min(q, len(left))+1):
            for others in combinations(left[1:], size-1):
                part = (left[0],)+others
                rest = tuple(i for i in left if i not in part)
                for tail in rec(rest, slots-1):
                    yield (part,)+tail
    yield from rec(tuple(range(n)), k)


def key(indices):
    return ",".join(map(str, indices))


def solve(a, k, q, bits=23, tolerance=Q(0), mode="exact", exhaustive=False,
          seed=19043, samples=40, root_bits=None):
    s = perturb(a, k, q, tolerance, mode)
    err = norm(sub(s, a), bits)
    require(err[1] <= tolerance, "uncertified input error")
    proof = roots.isolate(s, root_bits or max(116, bits+8*q+40))
    pts = list(roots.unpack(proof))
    require(len(pts) <= k*q, "degree capacity")
    trials = assign.proposals(pts, k, q, seed, samples)
    status, cyclic = cheng(s, pts, k)
    if cyclic is not None:
        trials["cheng"] = cyclic
    records = {}

    @lru_cache(maxsize=None)
    def group(row):
        low, high, witness = block(pts, row, bits)
        records[key(row)] = witness
        return low, high

    def weight(groups, side):
        return s[-1]*prod(group(tuple(row))[side] for row in groups)
    if exhaustive:
        require(len(pts) <= 14, "exhaustive search is for small instances")
        best = min(partitions(len(pts), k, q), key=lambda g: weight(g, 1))
        trials["enumeration"] = [list(g) for g in best]
    choice = min(trials, key=lambda t: weight(trials[t], 1))
    for gs in trials.values():
        weight(gs, 1)
    return {"kind": "product", "variant": mode, "polynomial": s, "bias": err[2:],
            "roots": proof, "norms": records, "bins": trials, "choice": choice,
            "compiled": compile_factors(s, pts, trials[choice]),
            "exhaustive": exhaustive, "cheng": status, "seed": seed, "samples": samples,
            "target_norm": norm(a, bits)[2:], "response_norm": norm(s, bits)[2:]}



def compile_factors(s, pts, chosen, cert_bits=34):
    """Return explicit dyadic real and imaginary parts for direct block encodings.

    Certification uses the actual expanded residual. No algebraic root or
    hardware phase is represented by an unchecked rounded decimal.
    """
    from poly import sqrt_bounds
    rows, amplitude = [], Q(s[-1])
    for group in chosen:
        re, im, den = [1], [0], 1
        for i in group:
            x, y, _ = pts[i]
            b = max(x.denominator, y.denominator)
            x, y, den = int(x*b), int(y*b), den*b
            re, im = add(mul(re, [-x, b]), scale(im, y)), sub(mul(im, [-x, b]), scale(re, y))
        squared = add(mul(re, re), mul(im, im))
        high = norm([Q(x, den*den) for x in squared], cert_bits)[1]
        re, im = [Q(x, den) for x in re], [Q(x, den) for x in im]
        unit = sqrt_bounds(high, cert_bits+len(group)+8)[1]*(1+Q(1, 1 << (cert_bits-2)))
        rows.append((re, im, unit))
        amplitude *= unit*unit
    p = 76+max(0, amplitude.numerator.bit_length()-amplitude.denominator.bit_length())
    # Coefficient rounding in Chebyshev coordinates avoids power-basis loss.
    for shift in (0, 64):
        factors, test = [], [1]
        for re, im, unit in rows:
            n = 1 << (p+shift)
            def convert(c):
                return from_cheb([Q(round(t*n/unit), n) for t in to_cheb(c)])
            a, b = convert(re), convert(im)
            magnitude = add(mul(a, a), mul(b, b))
            lo, hi, x, tree = norm(magnitude, cert_bits)
            require(hi <= 1, "rounded filter exceeds unit norm")
            factors.append(dict(real=a, imag=b, witness=[x, tree]))
            test = mul(test, magnitude)
        residual = sum(abs(c) for c in to_cheb(sub(s, scale(test, amplitude))))
        if residual <= Q(1, 1 << 44):
            return dict(factors=factors, amplitude=amplitude, tolerance=Q(1, 1 << 44))
    raise ArithmeticError("increase --root-bits for the compiled filter")

