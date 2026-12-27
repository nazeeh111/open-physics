"""Independent, standard-library certificate reader.

No numerical optimization, root extraction, imports from the generator,
or reliance on Python assert statements. Polynomial identities are checked
at more distinct rational points than their degrees.
"""
from fractions import Fraction as Q
from math import comb, prod, lcm
from pathlib import Path
import json


def insist(p, reason):
    if not p:
        raise ValueError(reason)


def rational(x):
    insist(type(x) in (str, int, Q), "nonrational value")
    return Q(x)


def nat(x, minimum=0):
    insist(type(x) is int and x >= minimum, "bad integer")
    return x


def pairs(rows):
    d = dict(rows)
    insist(len(d) == len(rows), "duplicate JSON key")
    return d


def invalid(x):
    raise ValueError("invalid number, quote exact rational data: "+x)


def load(file):
    return json.loads(Path(file).read_text(), object_pairs_hook=pairs,
                      parse_float=invalid, parse_constant=invalid)


def polynomial(p, limit=None):
    insist(type(p) is list and p, "expected coefficient array")
    if limit is not None:
        insist(len(p)-1 <= limit, "excess degree")
    a = [rational(c) for c in p]
    insist(len(a) == 1 or a[-1], "leading zero")
    return a


def evaluate(p, x):
    ans = 0
    for c in p[::-1]:
        ans = ans*x+c
    return ans


def cheb(n, x):
    a, b = 1, x
    for _ in range(n):
        a, b = b, 2*x*b-a
    return a


def plus(a, b):
    return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def multiply(a, b):
    if any(type(x) is Q for x in a) or any(type(x) is Q for x in b):
        den = lcm(*(x.denominator for x in a))
        div = lcm(*(x.denominator for x in b))
        u = [x.numerator*(den//x.denominator) for x in a]
        v = [x.numerator*(div//x.denominator) for x in b]
        return [Q(x, den*div) for x in multiply(u, v)]
    out = [0]*(len(a)+len(b)-1)
    for i in range(len(a)):
        for j in range(len(b)):
            if a[i] and b[j]:
                out[i+j] += a[i]*b[j]
    return out


def target(inp):
    k, q = nat(inp["k"], 1), nat(inp["q"], 1)
    p = polynomial(inp["coefficients"], 2*k*q)
    basis = inp.get("basis", "power")
    insist(basis in {"power", "chebyshev"}, "unknown basis")
    if basis == "chebyshev":
        out = [0]
        u, v = [1], [0, 1]
        for a in p:
            out = plus(out, [a*z for z in u])
            u, v = v, plus([0]+[2*z for z in v], [-z for z in u])
        p = out
    insist(any(p), "zero target")
    return k, q, p


def controls(p):
    """Use (1+z)^n p((z−1)/(z+1)) to recover Bernstein controls."""
    n = len(p)-1
    denom = lcm(*(x.denominator for x in p))
    c = [int(denom*p[-1])]
    for j in range(1, n+1):
        val = int(denom*p[n-j])
        c = [val*comb(j, i)+u-v
             for i, (u, v) in enumerate(zip([0]+c, c+[0]))]
    d = lcm(*(comb(n, i) for i in range(n+1)))
    return [x*(d//comb(n, i)) for i, x in enumerate(c)], d*denom


def enclosure(p, proof):
    x, tree = proof
    x = rational(x)
    if type(tree) is dict:
        insist(set(tree) == {"shift", "hull"} and type(tree["hull"]) is str,
               "invalid compact witness")
        shift = tree["shift"]
        insist(type(shift) is int and abs(shift) <= 131072, "compact shift")
        scale = Q(2)**shift
        # Round down on a dyadic lattice. Bound the uniform difference
        # by the sum of the nonnegative coefficient remainders.
        den = lcm(*(c.denominator for c in p))
        nums = [c.numerator*(den//c.denominator)*scale.denominator for c in p]
        base = den*scale.numerator
        integers = [v//base for v in nums]
        tail = Q(sum(nums)-base*sum(integers), den*scale.denominator)
        lo, hi = enclosure(integers, [x, tree["hull"]])
        return max(Q(0), scale*lo-tail), scale*hi+tail
    insist(abs(x) <= 1 and type(tree) is str, "invalid norm witness")
    if tree == "cosine":
        return abs(evaluate(p, x)), cosine_bound(p)
    n = len(p)-1
    b, d = controls(p)
    stack = [(b, d)]
    upper = Q(0)
    for char in tree:
        insist(stack and char in "01", "invalid split code")
        a, den = stack.pop()
        if char == "0":
            upper = max(upper, Q(max(map(abs, a)), den))
        else:
            # de Casteljau with common integer denominator at each depth
            left, right = [], []
            while a:
                left.append(a[0] << (len(a)-1))
                right.append(a[-1] << (len(a)-1))
                a = [a[i]+a[i+1] for i in range(len(a)-1)]
            stack.extend(((right[::-1], den << n), (left, den << n)))
    insist(not stack, "missing child proof")
    lower = abs(evaluate(p, x))
    insist(lower <= upper, "inconsistent norm certificate")
    return lower, upper


def cosine_bound(p):
    """Use independent binomial expansion of (cos t)^j."""
    n = len(p)
    den = lcm(*(x.denominator for x in p))
    c = [0]*n
    for j, a in enumerate(p):
        if not a:
            continue
        z = a.numerator*(den//a.denominator) << (n-j)
        for t in range(j+1):
            c[abs(j-2*t)] += z*comb(j, t)
    return Q(sum(map(abs, c)), den << n)


def check_row(row, degree):
    p = polynomial(row["polynomial"], degree)
    b = rational(row["bound"])
    _, hi = enclosure(p, row["witness"])
    insist(b > 0 and (hi <= b or cosine_bound(p) <= b), "uncertified continuous norm")
    return p, b


def check_effects(a, k, q, proof):
    total = Q(0)
    funcs = []
    for r in proof["rows"]:
        step = nat(r.get("step", 2*q), 1)
        trials = nat(r["trials"])
        odd = nat(r["odd"])
        insist(odd < 2 and step <= 2*q, "invalid carrier")
        present = r["local"] is not None
        insist(odd+trials+present <= k, "too many local measurements")
        p, ub = check_row(r["local"], 2*q) if present else ([1], 1)
        s = [rational(b) for b in r["table"]]
        insist(len(s) == trials+1, "count table length")
        total += ub*max(map(abs, s))
        funcs.append((p, step, odd, trials, s))
    insist(total == rational(proof["bound"]), "range mismatch")
    for x in range(-k*q, k*q+1):
        y = 0
        for p, step, odd, n, scores in funcs:
            u = Q(1+cheb(step, x), 2)
            b = sum(scores[i]*comb(n, i)*u**i*(1-u)**(n-i) for i in range(n+1))
            y += b*evaluate(p, x)*cheb(q, x)**odd
        insist(y == evaluate(a, x), "outcome calibration identity")
    return total


def check_squares(a, k, q, proof):
    rows = [check_row(row, q) for row in proof["factors"]]
    total = Q(0)
    terms = []
    for t in proof["terms"]:
        ids, c = t["factors"], rational(t["weight"])
        insist(len(ids) <= k and all(nat(j)<len(rows) for j in ids), "invalid factor list")
        total += abs(c)*prod(rows[j][1]**2 for j in ids)
        terms.append((ids, c))
    insist(total == rational(proof["bound"]), "signed weight mismatch")
    for x in range(-k*q, k*q+1):
        y = [evaluate(p, x)**2 for p, _ in rows]
        result = sum(c*prod(y[j] for j in ids) for ids, c in terms)
        insist(result == evaluate(a, x), "signed square identity")
    return total



def root_list(s, layers):
    """Verify a polynomial identity and Gershgorin disks, without eigenvalues."""
    insist(s[-1] > 0 and len(s) % 2 == 1, "not a positive even-degree polynomial")
    expected = [1]
    points = []
    for entry in layers:
        f = entry["f"]
        m = len(f)-1
        insist(m > 0 and all(type(c) is int for c in f) and f[-1] > 0, "bad layer")
        copies = nat(entry["multiplicity"], 1)
        insist(len(expected)+m*copies <= len(s), "layer too large")
        for _ in range(copies):
            expected = multiply(expected, f)
        base = 1 << nat(entry["precision"], 1)
        full = []
        for x, y, r in entry["upper"]:
            insist(type(x) is int and type(y) is int and type(r) is int and
                   y >= 0 and r >= 0, "nonintegral disk")
            insist(y > r if y else copies % 2 == 0, "root type or parity")
            full.append((x, y, r))
            if y:
                full.append((x, -y, r))
            points.extend([(Q(x, base), Q(y, base), Q(r, base))] *
                          (copies if y else copies//2))
        insist(len(full) == m, "missing root centers")
        for i, (x, y, r) in enumerate(full):
            # Check m |f(z_i)/[a_m prod_{j != i}(z_i−z_j)]| <= r/base.
            a, b = f[-1], 0
            for j in reversed(range(m)):
                a, b = a*x-b*y+f[j]*(base**(m-j)), b*x+a*y
            bottom = f[-1]**2
            for j, (u, v, r2) in enumerate(full):
                if i == j:
                    continue
                d = (x-u)**2+(y-v)**2
                insist(d > (r+r2)**2, "overlapping root disks")
                bottom *= d
            insist(m*m*(a*a+b*b) <= r*r*bottom, "uncertified disk radius")
    insist(len(expected) == len(s) and
           all(x*s[-1] == y*expected[-1] for x, y in zip(expected, s)),
           "layer product differs from claimed polynomial")
    insist(2*len(points)+1 == len(s), "root object count")
    return points


def center_data(points, block):
    # Multiply integer homogeneous quadratics before removing the common scale.
    center, large, base, divisor = [1], 1, 1, 1
    for i in block:
        a, b, e = points[i]
        h = lcm(a.denominator, b.denominator, e.denominator)
        x, y, r = int(a*h), int(b*h), int(e*h)
        divisor *= h*h
        center = multiply(center, [x*x+y*y, -2*x*h, h*h])
        bound = (h+abs(x))**2+y*y
        base *= bound
        large *= bound+r*(2*h+2*abs(x)+2*y+r)
    return [Q(c, divisor) for c in center], Q(large-base, divisor)


def individual(points, block, witness):
    center, err = center_data(points, block)
    lo, hi = enclosure(center, witness)
    return max(Q(0), lo-err), hi+err


def endpoint_maxima(points, block):
    """Prove that the true squared modulus peaks at a specified endpoint.

    Each Bernstein control of a power x^j at any order >= j belongs to [-1,1].
    Thus the power coefficient l1 error from center_data bounds the change
    in every control, including the endpoint. The true product is nonnegative.
    """
    if not block:
        return {-1, 1}
    center, err = center_data(points, block)
    b, den = controls(center)
    gap = 2*err*den
    ends = set()
    if b[0]-max(b[1:]) >= gap:
        ends.add(-1)
    if b[-1]-max(b[:-1]) >= gap:
        ends.add(1)
    return ends


def all_splits(n, k, q):
    """Restricted-growth strings with at most k symbols, each used ≤q."""
    bins = []
    def visit(i):
        if i == n:
            yield tuple(map(tuple, bins))+((),)*(k-len(bins))
            return
        for block in bins:
            if len(block) < q:
                block.append(i)
                yield from visit(i+1)
                block.pop()
        if len(bins) < k:
            bins.append([i])
            yield from visit(i+1)
            bins.pop()
    yield from visit(0)


def check_direct(a, k, q, proof, tolerance):
    s = polynomial(proof["polynomial"], 2*k*q)
    insist(proof["variant"] in ("exact", "carrier", "mesh"), "variant")
    insist(type(proof["exhaustive"]) is bool, "invalid search flag")
    if proof["variant"] == "exact":
        insist(s == a, "exact target mismatch")
    err = plus(s, [-x for x in a])
    error = enclosure(err, proof["bias"])[1]
    insist(error <= tolerance, "absolute bias exceeds request")
    pts = root_list(s, proof["roots"])
    n = len(pts)
    truth = enclosure(a, proof["target_norm"])
    response = enclosure(s, proof["response_norm"])
    insist(truth[0] > 0 and response[0] > 0, "vacuous normalization")
    cache = {}

    def interval(ids):
        block = tuple(ids)
        if block not in cache:
            witness = proof["norms"][",".join(map(str, block))]
            cache[block] = individual(pts, block, witness)
        return cache[block]

    def evaluate_bins(groups):
        insist(len(groups) == k and all(len(t) <= q for t in groups), "size cap")
        flat = [nat(i) for g in groups for i in g]
        insist(sorted(flat) == list(range(n)), "missing or repeated root")
        lo = s[-1]*prod(interval(row)[0] for row in groups)
        hi = s[-1]*prod(interval(row)[1] for row in groups)
        return max(response[0], lo), hi

    trials = {key: evaluate_bins(bins) for key, bins in proof["bins"].items()}
    name = proof["choice"]
    lo, hi = trials[name]
    result = dict(amplitude=(lo, hi), norm=truth, response_norm=response, bias=error,
                  variant=proof["variant"], optimality_for="target" if s == a else "response",
                  normalized_sq=(max(1, lo/response[1]), hi/response[0]),
                  choice=name, alternatives=trials)
    if "angle_balance" in proof:
        from angle_check import audit
        insist("angles" in trials and "angle-stride" in trials, "missing angle allocation")
        result.update(audit(pts, k, proof["bins"]["angles"], proof["angle_balance"],
                            proof["bins"]["angle-stride"]))
    if proof["exhaustive"]:
        insist(n <= 14, "exhaustive cap")
        tags = [(j, i) for j, layer in enumerate(proof["roots"])
                for i, (_, y, _) in enumerate(layer["upper"])
                for _ in range(layer["multiplicity"] if y else layer["multiplicity"]//2)]
        def signature(groups):
            return sorted(sorted(tags[i] for i in g) for g in groups)
        chosen = signature(proof["bins"][name])
        competitors, count, found = None, 0, False
        for bins in all_splits(n, k, q):
            lower, _ = evaluate_bins(bins)
            count += 1
            if signature(bins) == chosen:
                found = True
            else:
                competitors = lower if competitors is None else min(competitors, lower)
        insist(found and count > 0, "incomplete enumeration")
        exact = competitors is None or hi <= competitors
        ends = {-1, 1}
        for block in proof["bins"][name]:
            ends &= endpoint_maxima(pts, block)
            if not ends:
                break
        if ends:
            peak = evaluate(s, max(ends))
            insist(lo <= peak <= hi and peak > 0, "inconsistent common maximum")
            trials[name] = (peak, peak)
            result.update(amplitude=(peak, peak), response_norm=(peak, peak),
                          normalized_sq=(Q(1), Q(1)), common_maximum=max(ends))
            exact = True
        result.update(partitions=count, optimal=exact,
                      ratio_sq=Q(1) if exact else hi/min(competitors, lo))
    # A common endpoint certificate can tighten the chosen interval to a
    # singleton. Compare the resulting certified prices, including that gain.
    insist(trials[name][1] == min(u for _, u in trials.values()),
           "inferior certified selection")
    compiled = proof["compiled"]
    insist(len(compiled["factors"]) == k, "compiled thread count")
    actual = [Q(1)]
    for item in compiled["factors"]:
        re = polynomial(item["real"], q)
        im = polynomial(item["imag"], q)
        insist(all(v.denominator & (v.denominator-1) == 0 for v in re+im),
               "non-dyadic compiled coefficient")
        squared = plus(multiply(re, re), multiply(im, im))
        insist(enclosure(squared, item["witness"])[1] <= 1, "compiled response overflows")
        actual = multiply(actual, squared)
    amplitude = rational(compiled["amplitude"])
    insist(amplitude > 0, "compiled scale")
    rounding = cosine_bound(plus(s, [-amplitude*x for x in actual]))
    insist(rounding <= rational(compiled["tolerance"]) <= Q(1, 1 << 44),
           "compiled residual or unapproved tolerance")
    result.update(implemented=amplitude, rounding=rounding)
    return result


def verify(inp, proof):
    k, q, a = target(inp)
    tol = rational(inp.get("error", 0))
    insist(tol >= 0, "negative tolerance")
    kind = proof["kind"]
    if kind == "product":
        return check_direct(a, k, q, proof, tol)
    if kind == "effects":
        amp = check_effects(a, k, q, proof)
    elif kind == "appendix":
        amp = check_appendix(a, k, proof)
    elif kind == "squares":
        amp = check_squares(a, k, q, proof)
    else:
        raise ValueError("unknown certificate type")
    result = dict(amplitude=(amp, amp), bias=Q(0))
    if kind == "appendix":
        result.update(word_depth=proof["depth"], requested_amplitude_cap=q,
                      within_requested_cap=proof["depth"] <= q)
    return result


def summary(result, bits=32):
    """Outward rounded report. The check itself uses unrounded fractions."""
    def floorq(x):
        p = (x*(1 << bits))//1
        return Q(p, 1 << bits)
    def up(x):
        return -floorq(-x)
    out = {}
    for key, val in result.items():
        if type(val) is tuple:
            out[key] = [str(floorq(val[0])), str(up(val[1]))]
        elif type(val) is Q:
            out[key] = str(up(val))
        elif key == "alternatives":
            out[key] = summary(val, bits)
        else:
            out[key] = val
    return out


def cli():
    import argparse
    ap = argparse.ArgumentParser(description="Independently verify a PQSP proof against a target.")
    ap.add_argument("target")
    ap.add_argument("proof")
    args = ap.parse_args()
    print(json.dumps(summary(verify(load(args.target), load(args.proof))), indent=2))



def check_appendix(a, k, proof):
    """Check the actual expansion and its stated degree and cost bounds."""
    d = nat(proof["depth"])
    terms = []
    top = 0
    for row, c in proof["terms"]:
        insist(len(row) <= k+1 and all(nat(n, 1) <= d for n in row), "bad word")
        f = sorted(row, reverse=True)
        if len(f) > k:
            insist(f[-1]+f[-2] <= d, "word does not fit reported cap")
        top = max(top, 2*sum(row))
        terms.append((row, rational(c)))
    cost = sum(abs(w) for _, w in terms)
    insist(cost == rational(proof["bound"]), "wrong Appendix weight")
    n = max(len(a)-1, top)
    for x in range(-n//2, -n//2+n+1):
        insist(evaluate(a, x) == sum(w*prod(cheb(j, x)**2 for j in word)
                                      for word, w in terms), "Appendix identity")
    return cost


if __name__ == "__main__":
    cli()
