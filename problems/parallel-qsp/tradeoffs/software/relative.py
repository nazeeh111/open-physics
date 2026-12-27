"""Search multiplicative changes while retaining the exact target factor.

Input requires relative_error. The algebraic factors always have the
specified accuracy. The optional dyadic implementation is included only
after a second, independent check of the multiplier and quotient.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from math import prod, lcm
from pathlib import Path
from poly import (read, save, number, parse, require, norm, mul, sub, add, scale,
                  power, product, T, sqrt_bounds)
from roots import isolate, unpack
from direct import block
from assign import proposals
from relative_check import verify, interval
from check import cosine_bound, evaluate
from cover_check import endpoint


def ratios(t, eps):
    yield "original", [Q(1)], None
    if not eps:
        return
    yield "rescale", [1-eps], None
    # Evaluate three mechanisms for the largest spare degree and a
    # smaller degree. A constant normalization is a useful baseline.
    for d in sorted({t, t//2}-{0}):
        yield f"carrier-{d}", add([1], scale(T(2*d), 9*eps/10)), None
        if d % 2 == 0:
            yield f"extreme-{d}", add([1], scale(T(2*d), eps)), None
        for scale_den in (4, 5, 64):
            gamma = eps/scale_den
            h = add([1-eps], scale(power(sub(T(d), [1]), 2), gamma))
            yield f"tilt-{d}-{scale_den}", h, dict(tilt=d, gamma=gamma)
        for step in sorted({1, 2, max(1, d//4)}):
            count = d//step
            if count < 2:
                continue
            # Product over all count-th roots of unity of
            # (1 - omega*c*T_step), c^count = eps/3, then square.
            g = power(sub([1], scale(power(T(step), count), eps/3)), 2)
            yield f"cycle-{step}-{count}", scale(g, (1-eps)/(1-eps/3)**2), [step, count]


def two_site_bins(base, pts, k, q):
    """Two-site proposal. Extra roots displace a common ordinary root.

    Use the squared endpoint ratios at the centers. Pads have ratio 1.
    Sorting by the size of the correction puts the small remainders
    last. These choices only propose a partition for the interval test.
    """
    defects = [i for i, (x, y, _) in enumerate(base) if x == -1 and not y]
    ordinary = [i for i in range(len(base)) if i not in defects]
    r, n = len(defects), len(pts)
    if not (0 < r < k and ordinary):
        return None
    x, y, _ = base[ordinary[0]]
    if y or not 0 < x < 1 or any(base[i][:2] != (x, y) for i in ordinary):
        return None
    threshold = ((1+x)/(1-x))**2
    weights = []
    for i in range(len(base), k*q):
        a, b, _ = pts[i] if i < n else (Q(0), Q(0), 0)
        den = (1-a)**2+b*b
        if not den:
            return None
        weights.append((((1+a)**2+b*b)/den, i))
    rows = [[j] for j in defects]+[[] for _ in range(k-r)]
    for start, width, positive in [(0, r, True), (r, k-r, False)]:
        pool = sorted((v for v in weights if (v[0] > threshold) == positive),
                      reverse=positive)
        for idx, (_, obj) in enumerate(pool):
            # Pair first and last of each full block of 2*width.
            j = idx % (2*width)
            rows[start+min(j, 2*width-1-j)].append(obj)
    if any(len(row) > q for row in rows):
        return None
    for row in rows:
        while len(row) < q:
            row.append(ordinary.pop())
    return [[i for i in row if i < n] for row in rows]


def trial(a, k, q, base, h, bits, precision, samples, seed, eps):
    extra = isolate(h, precision)
    pts = base+list(unpack(extra))
    active = max(1, (len(pts)+q-1)//q)
    require(active <= k, "carrier exceeds budget")
    options = []
    special = two_site_bins(base, pts, k, q)
    if special is not None:
        options.append(("two-site", [tuple(sorted(row)) for row in special]))
    for slots in sorted({k, active}):
        if slots == 1 or not pts:
            candidates = {"single": [list(range(len(pts)))]+[[] for _ in range(slots-1)]}
        else:
            candidates = proposals(pts, slots, q, seed, samples)
        for name, groups in candidates.items():
            rows = sorted([tuple(sorted(row)) for row in groups]+[()]*(k-slots))
            options.append((name+"-"+str(slots), rows))

    @lru_cache(maxsize=None)
    def cost(row):
        return block(pts, row, bits)

    @lru_cache(maxsize=None)
    def peaks(row):
        return endpoint(pts, row) == 1

    lower = (1-eps)*evaluate(a, 1)

    def score(item):
        if evaluate(h, 1) == 1-eps and all(peaks(row) for row in item[1]):
            return lower
        return a[-1]*h[-1]*prod(cost(row)[1] for row in item[1])

    label, rows = min(options, key=score)
    return (score((label, rows)),
            dict(quotient=h, extra=extra, bins=[list(row) for row in rows], proposal=label,
                 witnesses=[cost(row)[2] for row in rows]))


def rational_roots(a, pts, bound=10**8):
    # This recovery is only a proposal. The full coefficient identity
    # below and the independent printed-data checker decide success.
    roots = [(x.limit_denominator(bound), y.limit_denominator(bound)) for x, y, _ in pts]
    factors = [[x*x+y*y, -2*x, 1] for x, y in roots]
    if scale(product(factors), a[-1]) != a:
        return None
    return roots


def exact_zero_program(a, roots, entry, tol):
    """Normalize by a scalar dyadic rounding, never by rounding each coefficient."""
    h = entry["quotient"]
    extra = entry["extra"]
    # An extremal polynomial has no room at either end of the
    # prescribed tolerance. Re-isolate a slightly smaller perturbation
    # for the second implementation, then verify it from coefficients.
    if tol and not entry.get("form") and len(h)>1 and cosine_bound(sub(h, [1])) == tol:
        h = add([1], scale(sub(h, [1]), 1-Q(1, 2**48)))
        extra = isolate(h, max(row["precision"] for row in extra))
    more = [(x, y) for x, y, _ in unpack(extra)]
    pts = roots+more
    top = a[-1]*h[-1]
    factors = []
    for row in entry["bins"]:
        re, im = [Q(1)], [Q(0)]
        for i in row:
            x, y = pts[i]
            re, im = add(mul(re, [-x, 1]), scale(im, y)), sub(mul(im, [-x, 1]), scale(re, y))
        den = lcm(*(z.denominator for z in re+im))
        odd = den//(den & -den)
        square = add(mul(re, re), mul(im, im))
        upper = norm(square, 38)[1]
        radius = sqrt_bounds(upper, 105+4*len(row))[1]
        grid = 1 << (96+odd.bit_length()+max(0, radius.numerator.bit_length()
                                               -radius.denominator.bit_length()))
        coeff = Q(odd*(grid//(odd*radius)), grid)
        require(coeff > 0, "scalar precision")
        sq = scale(square, coeff*coeff)
        _, hi, probe, tree = norm(sq, 38)
        require(hi <= 1, "normalization check")
        top /= coeff*coeff
        factors.append(dict(real=scale(re, coeff), imag=scale(im, coeff), witness=[probe, tree]))
    quotient = scale(product([[x*x+y*y, -2*x, 1] for x, y in more]), h[-1])
    error = cosine_bound(sub(quotient, h))
    lo, hi = interval(h, entry.get("form"), tol)
    require(lo > error, "refine extra disks")
    adjust = max(Q(1), (1-tol)/(lo-error))
    require(adjust*(hi+error) <= 1+tol, "increase root precision for relative error")
    return dict(multiplier=adjust*top, factors=factors, dilation=adjust,
                quotient=scale(quotient, adjust))


def compatible(inp, proof, previous, bits, limit=None):
    """Transfer a prior solution if both caps grow and the response is unchanged.

    Reuse the old additional roots and reprice the proposed allocation
    on the current target disks. Check the dyadic implementation again.
    """
    k, q, a = parse(inp)
    old = previous["target"]
    require(old["k"] <= k and old["q"] <= q, "incompatible caps")
    known = verify(dict(inp, k=old["k"], q=old["q"]), previous)
    current = verify(inp, proof)
    best = known["choice"]
    entry = dict(previous["trials"][best])
    h = list(map(number, entry["quotient"]))
    require(limit is None or len(h)-1 <= 2*limit, "reuse exceeds requested limit")
    name = f'reuse-{old["k"]}-{old["q"]}-'+best
    rows = entry["bins"]+[[] for _ in range(k-old["k"])]
    pts = list(unpack(proof["target_roots"]))+list(unpack(entry["extra"]))
    costs = [block(pts, row, bits) for row in rows]
    entry.update(bins=rows, witnesses=[c[2] for c in costs])
    tol = number(inp["relative_error"])
    score = a[-1]*h[-1]*prod(c[1] for c in costs)
    if evaluate(h, 1) == 1-tol and all(endpoint(pts, row) == 1 for row in rows):
        score = (1-tol)*evaluate(a, 1)
    previous_score = current["trials"][current["choice"]][1]
    if score > previous_score or (score == previous_score and
            ("multiplier" not in known or ("multiplier" in current and
             known["multiplier"] >= current["multiplier"]))):
        return proof
    if "compiled" in proof and "compiled" not in previous:
        return proof
    # The same smaller-cap search can itself have been improved.
    while name in proof["trials"]:
        name += "-new"
    out = dict(proof, choice=name, trials={**proof["trials"], name: entry})
    if "compiled" in proof:
        impl = previous["compiled"]
        pad = [dict(real=[1], imag=[0], witness=[1, "0"]) for _ in range(k-old["k"])]
        out["compiled"] = dict(impl, factors=impl["factors"]+pad)
    verify(inp, out)
    return out


def solve(inp, bits=28, samples=40, seed=19043, checkpoint=None, limit=None, dyadic=True,
          adjust=1, reuse=None):
    k, q, a = parse(inp)
    eps = number(inp["relative_error"])
    require(0 <= eps < 1 and 2 <= bits <= 256 and samples >= 0, "parameters")
    precision = max(144, bits+10*q+64,
                    (eps.denominator.bit_length() if eps else 0)+12*q+48)
    if checkpoint is not None:
        old = verify(inp, checkpoint)
        target = checkpoint["target_roots"]
        trials = {key: dict(row, quotient=[number(v) for v in row["quotient"]])
                  for key, row in checkpoint["trials"].items()}
        scores = {key: v[1] for key, v in old["trials"].items()}
    else:
        target = isolate(a, precision)
        scores, trials = {}, {}
    base = list(unpack(target))
    spare = k*q-len(base)
    if limit is not None:
        require(0 <= limit <= spare, "invalid degree limit")
        spare = limit
    require(all(len(t["quotient"]) <= 2*spare+1 for t in trials.values()),
            "checkpoint uses more spare degree than requested")
    for name, h, form in ratios(spare, eps):
        if name not in trials:
            scores[name], trials[name] = trial(a, k, q, base, h, bits, precision,
                                             samples, seed, eps)
            if form is not None:
                trials[name]["form"] = form
    require(type(adjust) is int and adjust >= 0, "number of adjustment starts")
    if eps and adjust and evaluate(a, 1) > 0:
        from relative_adjust import improve
        options = sorted((n for n in scores if trials[n]["extra"] and
                          trials[n].get("form") != "bernstein"), key=lambda n: (scores[n], n))
        for key in options[:adjust]:
            label = "adjust-"+key
            if label in trials:
                break
            try:
                candidate = improve(base, trials[key], eps, bits, precision)
            except (ArithmeticError, ValueError):
                # A numerical proposal can fail a continuous test.
                continue
            if candidate is not None:
                trials[label] = candidate
                scores[label] = (1-eps)*evaluate(a, 1)
                break
    # A tied algebraic trial can have a worse dyadic implementation.
    incumbent = checkpoint["choice"] if checkpoint is not None else None
    best = min(scores, key=lambda n: (scores[n], n != incumbent, n))
    proof = dict(format="relative-1", target_roots=target, norm=norm(a, bits)[2:],
                 target=dict(k=k, q=q, power=a, tol=eps),
                 choice=best, trials=trials)
    retain = dyadic and best == incumbent and "compiled" in checkpoint
    pts = rational_roots(a, base) if dyadic and not retain else None
    if retain:
        proof["compiled"] = checkpoint["compiled"]
    elif pts is not None:
        if trials[best].get("form") == "bernstein":
            from relative_adjust import compile_slopes
            proof["compiled"] = compile_slopes(a, pts, trials[best], eps)
        else:
            proof["compiled"] = exact_zero_program(a, pts, trials[best], eps)
    verify(inp, proof)
    return proof if reuse is None else compatible(inp, proof, reuse, bits, limit)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--resume", type=Path)
    ap.add_argument("--reuse", type=Path, help="checked solution with smaller caps")
    ap.add_argument("--limit", type=int, help="maximum extra amplitude degree")
    ap.add_argument("--algebraic-only", action="store_true", help="skip dyadic conversion")
    ap.add_argument("--bits", type=int, default=28)
    ap.add_argument("--adjust", type=int, default=1, help="tries at moving the extra roots")
    ap.add_argument("--samples", type=int, default=40)
    args = ap.parse_args()
    insist_paths = [p.resolve() for p in (args.input, args.resume, args.reuse) if p]
    require(args.output.resolve() not in insist_paths, "protect sources")
    data = read(args.input)
    def checked_source(path):
        if path is None:
            return None
        source = read(path)
        require(isinstance(source, dict), "expected a relative certificate")
        return source

    result = solve(data, args.bits, args.samples,
                   checkpoint=checked_source(args.resume), limit=args.limit,
                   dyadic=not args.algebraic_only, adjust=args.adjust,
                   reuse=checked_source(args.reuse))
    save(args.output, result)
    stats = verify(read(args.input), read(args.output))
    print(stats["choice"], "squared upper bound", float(stats["algebraic"][1]),
          "dyadic implementation", "compiled_error" in stats)
