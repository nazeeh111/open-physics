#!/usr/bin/env python3
"""Independent exact checker. No solver imports, floating-point tests, or asserts."""
import argparse
import json
from fractions import Fraction
from math import comb, prod
from pathlib import Path


def require(test, reason):
    if not test:
        raise ValueError(reason)


def integer(x, low=None):
    require(type(x) is int and (low is None or x >= low), "integer out of range")
    return x


def convolution(a, b):
    c = [0]*(len(a)+len(b)-1)
    for j, y in enumerate(b):
        for i, x in enumerate(a):
            c[i+j] += x*y
    return c


def certify_layers(r, root_data):
    """Reconstruct the primitive polynomial. Binomial expansion at each center."""
    B = 1 << integer(root_data["bits"], 4)
    centers, atoms = [], []
    result = [1]
    for layer in root_data["layers"]:
        d = integer(layer["power"], 1)
        f = [integer(x) for x in layer["coef"]]
        degree = len(f)-1
        require(0 < degree and degree*d < len(r) and f[-1] > 0, "bad layer")
        expected = 0
        for x, y in layer["centers"]:
            integer(x)
            integer(y, 0)
            require(y or d % 2 == 0, "odd real multiplicity")
            for b in ([y, -y] if y else [0]):
                require(all((x-u)**2+(b-v)**2 > 8**2 for u, v in centers),
                        "intersecting disks")
                centers.append((x, b))
                expected += 1
            atoms += [(x, y)]*(d if y else d//2)
            # Coefficients of B^degree f(z + h/B), z=(x+iy)/B.
            powers = [(1, 0)]
            for _ in range(degree):
                a, b = powers[-1]
                powers.append((x*a-y*b, x*b+y*a))
            size = []
            for j in range(degree+1):
                u = v = 0
                for i in range(j, degree+1):
                    mult = f[i]*B**(degree-i)*comb(i, j)
                    a, b = powers[i-j]
                    u += mult*a
                    v += mult*b
                size.append((max(abs(u), abs(v)) if j == 1 else abs(u)+abs(v))*4**j)
            require(size[1] > size[0]+sum(size[2:]), "failed Rouche comparison")
        require(expected == degree, "missing disks")
        for _ in range(d):
            result = convolution(result, f)
    require(len(result) == len(r) and len(atoms)*2+1 == len(r), "degree mismatch")
    require(all(a*r[-1] == b*result[-1] for a, b in zip(result, r)),
            "the root layers do not multiply to the requested polynomial")
    return B, atoms


def upper_check(z, B, S, limit):
    """Local power series about dyadic midpoints. Unrelated to Bernstein subdivision."""
    pending = [(0, B)]
    target = limit*B**(2*len(z))
    while pending:
        center, h = pending.pop()
        p = [1]
        for x, y in z:
            u = center-x
            error = 8*(B+abs(x)+y)+16
            p = convolution(p, [u*u+y*y+error, 2*h*u, h*h])
        if (p[0]+sum(map(abs, p[1:])))*S <= target:
            continue
        require(p[0]*S <= target and h > 1, "upper norm test failed")
        step = h//2
        pending.extend([(center-step, step), (center+step, step)])


def assignment_minimum(rows, state, todo, cap):
    """Exact residual capacity DP. No sorting of ratios or relaxed capacities."""
    cost = prod(row[i] for row, g in zip(rows, state) for i in g)
    dp = {tuple(len(g) for g in state): cost}
    for i in todo:
        new = {}
        for counts, val in dp.items():
            for j, size in enumerate(counts):
                if size < cap:
                    v = val*rows[j][i]
                    updated = counts[:j]+(size+1,)+counts[j+1:]
                    if updated not in new or v < new[updated]:
                        new[updated] = v
        dp = new
    return min(dp.values())


def signature(bins, z, even):
    """Independent reflection of any bin preserves that bin's norm on [-1,1]."""
    def word(g):
        direct = tuple(sorted(z[i] for i in g))
        return min(direct, tuple(sorted((-x, y) for x, y in direct))) if even else direct
    return tuple(sorted(word(g) for g in bins))


def positive_unit(p):
    """Sufficient integer test for nonnegativity on [0,1] by subdivision."""
    pending = [(p, 0)]
    for _ in range(8192):
        if not pending:
            return True
        v, level = pending.pop()
        if v[0]+sum(min(t, 0) for t in v[1:]) >= 0:
            continue
        if v[0] < 0 or sum(v) < 0 or level >= 48:
            return False
        # 2^n p(t/2) and 2^n p((1+t)/2)
        a = [u << (len(v)-1-j) for j, u in enumerate(v)]
        b = [sum(a[j]*comb(j, i) for j in range(i, len(v))) for i in range(len(v))]
        pending.extend([(a, level+1), (b, level+1)])
    return False


def common_peak(bins, z, B, even):
    """Two sufficient exact proofs that the selected normalized objective equals one."""
    words = {tuple(sorted(z[i] for i in g)) for g in bins if g}
    if len(words) <= 1:
        return True
    center = edge = True
    for word in words:
        if not even or tuple(sorted((-x, y) for x, y in word)) != word:
            return False
        # Reflection plus uniqueness in each root disk makes this bin's
        # squared modulus Q even. Enclose the coefficients of B^(2m) Q.
        poly = [(1, 1)]
        for x, y in word:
            column = [(max(0, abs(x)-4)**2+max(0, y-4)**2,
                       (abs(x)+4)**2+(y+4)**2), (-2*B*(x+4), -2*B*(x-4)), (B*B, B*B)]
            nxt = [(0, 0)]*(len(poly)+2)
            for i, (a, b) in enumerate(poly):
                for j, (u, v) in enumerate(column):
                    terms = (a*u, a*v, b*u, b*v)
                    l, h = nxt[i+j]
                    nxt[i+j] = l+min(terms), h+max(terms)
            poly = nxt
        # A lower polynomial for B^(2m) (Q(0)-Q(sqrt(t)))/t, t>=0.
        center &= positive_unit([-h for _, h in poly[2::2]])
        # For Q(1)-Q(sqrt(t)), divide by 1-t and use tail sums.
        lower = [l for l, _ in poly[2::2]]
        edge &= positive_unit([sum(lower[j:]) for j in range(len(lower))])
        if not center and not edge:
            return False
    return center or edge


def tied_completions(chosen, rest, cap, target, z, even, rows, values, B, scale, threshold):
    """Sufficient test for a cut whose exact lower bound overlaps the incumbent."""
    if len(rest) > 10 or len(chosen)**len(rest) > 100000:
        return False
    def tied(p):
        if p == len(rest):
            if signature(chosen, z, even) == target:
                return True
            # A prefix may have been cut by a bound sharp only for one
            # completion. Evaluate bins separately before declining a proof.
            tests = list(rows)+[values(t) for t in (-B, 0, B)]
            def lower():
                return prod(max(prod(row[i] for i in group) for row in tests)
                            for group in chosen)
            if lower()*scale >= threshold:
                return True
            tests.extend(values(j*B//64) for j in range(-63, 64))
            return lower()*scale >= threshold
        for group in chosen:
            if len(group) < cap:
                group.append(rest[p])
                ok = tied(p+1)
                group.pop()
                if not ok:
                    return False
        return True
    return tied(0)


def check_cover(n, k, B, S, g, upper, anchor, cuts, values, target, z, even):
    """Enumerate viable equal-size subsets, then DP on remaining bitmasks.

    A cut at t gives a group lower bound relative to the common anchor.
    Multiplying the anchor values over all objects undoes the normalization.
    """
    from functools import lru_cache
    from itertools import combinations
    require(n >= k and n % k == 0, "cover requires full bins")
    size, unit = n//k, 2**64
    a = values(anchor)
    require(min(a) > 0, "zero anchor")
    rows = [tuple(unit*x//y for x, y in zip(values(t), a)) for t in cuts]
    goal = (g+1)*upper*B**(2*n)
    divider = (g+1)*prod(a)*S**k
    def ceil(x):
        return (x+divider-1)//divider

    threshold = ceil(goal*unit**size)
    need = ceil(goal*unit**n)
    if threshold <= unit**size:
        return 0, True
    indices = [[] for _ in range(n)]
    survivors = 0
    # Check every subset once, with early rejection at the first strong point.
    for group in combinations(range(n), size):
        score = unit**size
        for row in rows:
            bound = 1
            for i in group:
                bound *= row[i]
            if bound >= threshold:
                break
            if bound > score:
                score = bound
        else:
            survivors += 1
            indices[group[0]].append((sum(1 << i for i in group), score))

    @lru_cache(None)
    def best(mask):
        if mask == 0:
            return 1
        i = (mask & -mask).bit_length()-1
        return min((score*best(mask ^ part) for part, score in indices[i]
                    if part & mask == part), default=need)
    full = (1 << n)-1
    require(best(full)*(g+1) >= ceil(g*goal*unit**n), "insufficient cover")
    # The larger screening threshold retained every group that could
    # strictly improve the witness. Only exact ties may remain.
    def tied(mask, groups, value):
        if value*best(mask) >= need:
            return True
        if not mask:
            return signature(groups, z, even) == target
        i = (mask & -mask).bit_length()-1
        for part, score in indices[i]:
            if part & mask == part and value*score*best(mask ^ part) < need:
                group = [j for j in range(n) if part & (1 << j)]
                if not tied(mask ^ part, groups+[group], value*score):
                    return False
        return True
    return survivors, tied(full, [], 1)


def coefficients(items):
    require(type(items) in (list, tuple) and all(type(x) in (str, int, Fraction) for x in items),
            "coefficients must be integers or rational strings")
    return [Fraction(x) for x in items]


def rational_roots(layers, B):
    """Recover an exact rational in each real disk, or use the general bound."""
    result = []
    for layer in layers:
        f = layer["coef"]
        d = f[-1]
        for x, y in layer["centers"]:
            if y:
                return None
            p = (x*d+B//2)//B
            if abs(B*p-x*d) >= 4*d:
                return None
            root = Fraction(p, d)
            v = 0
            for c in reversed(f):
                v = v*root+c
            if v:
                return None
            result.append(root)
    return result


def separation_gap(roots, n, k):
    """Sufficient gap bits for an exact winner, including accidental ties.

    Use only after certify_layers. For each partition with raw monic
    product Q of squared norms, (A J)^(2n) Q is an algebraic integer.
    Its conjugates have magnitude at most H=(2 L J)^(2n). Two such
    numbers lie in a field of degree at most N. The nonzero norm of
    a difference is an integer with magnitude >= 1.
    """
    from math import factorial, lcm
    if k == 1 or k >= n:
        return 0
    m = (n+k-1)//k
    layers = roots["layers"]
    exact = rational_roots(layers, 1 << roots["bits"])
    if exact is None:
        # Scale the root variables by the lcm of layer leading coefficients.
        polynomials = [part["coef"] for part in layers]
        a = lcm(*(f[-1] for f in polynomials))
        L = max(a + (a//f[-1])*max(map(abs, f[:-1])) for f in polynomials)
        degree = prod(factorial(len(f)-1) for f in polynomials)
        d = 2*m
    else:
        a = lcm(*(x.denominator for x in exact))
        L = max([a]+[abs(x.numerator)*(a//x.denominator) for x in exact])
        degree = 1
        d = m
    J = factorial(d)
    N = degree*max(1, d-1)**(2*k)
    # No need to construct an integer with N bits.
    return N*(1+2*n*(2*L*J-1).bit_length())


def check(record, expected=None, threads=None, complete=False):
    require(record["format"] == "pqsp-1", "unrecognized format")
    r = coefficients(record["polynomial"])
    require(r and r[-1] > 0 and len(r) % 2 == 1, "expected positive leading, even degree")
    if expected is not None:
        require(r == coefficients(expected), "external input mismatch")
    B, z = certify_layers(r, record["roots"])
    job = record["job"]
    k = integer(job["k"], 1)
    if threads is not None:
        require(k == threads, "external thread count mismatch")
    n = len(z)
    cap = (n+k-1)//k
    precision = integer(job["accuracy"], 5)
    g = 1 << integer(job["gap"], 1)
    S = 1 << (precision+4*n+20)
    verified = set()
    samples = {}

    def values(t):
        require(abs(integer(t)) <= B, "bad abscissa")
        if t not in samples:
            samples[t] = tuple(max(abs(x-t)-4, 0)**2+max(y-4, 0)**2 for x, y in z)
        return samples[t]

    def norm(group, data):
        lo, hi, point = map(integer, data)
        require(0 < lo <= hi and ((hi-lo) << precision) <= lo, "invalid norm interval")
        tag = tuple(sorted(group)), lo, hi, point
        if tag not in verified:
            v = values(point)
            require(lo*B**(2*len(group)) <= S*prod(v[i] for i in group),
                    "lower sample failed")
            upper_check([z[i] for i in group], B, S, hi)
            verified.add(tag)
        return lo, hi

    def witness(w):
        bins, claims = w["bins"], w["norms"]
        require(len(bins) == len(claims) == k and all(len(a) <= cap for a in bins),
                "invalid sizes")
        require(sorted(integer(i, 0) for a in bins for i in a) == list(range(n)),
                "not a partition")
        q = [norm(a, b) for a, b in zip(bins, claims)]
        return prod(v[0] for v in q), prod(v[1] for v in q)

    rl, ru = norm(range(n), job["whole"])
    wl, wu = witness(job["best"])
    dl, du = rl*S**(k-1), ru*S**(k-1)
    comparisons = {}
    for name, w in job["baselines"].items():
        lo, hi = witness(w)
        comparisons[name] = (Fraction(lo, du), Fraction(hi, dl))
        require(wu <= hi, "incumbent worse than a baseline")
    if "pool" in job:
        from random import Random
        pool = job["pool"]
        eps = 1 << integer(pool["gap"], 1)
        rng = Random(integer(job["seed"]))
        perm = sorted(range(n), key=z.__getitem__)
        winner = job["baselines"]["pool"]
        top = prod(t[1] for t in winner["norms"])
        target = sorted(sorted(bin) for bin in winner["bins"])
        seen = False
        require(len(pool["choices"]) == integer(job["sample"], 1), "wrong pool size")
        for entry in pool["choices"]:
            rng.shuffle(perm)
            offsets = [j*(n//k)+min(j, n % k) for j in range(k+1)]
            bins = sorted(sorted(perm[l:r]) for l, r in zip(offsets, offsets[1:]))
            seen |= bins == target
            require(integer(entry, 0) < len(pool["points"]), "bad pool witness")
            marks = pool["points"][entry]
            require(len(marks) == k, "bad pool arity")
            low = prod(values(t)[i] for t, a in zip(marks, bins) for i in a)
            require((eps+1)*low*S**k >= eps*top*B**(2*n), "insufficient sample evidence")
        require(seen, "purported winner was not sampled")
    order = [integer(i) for i in job["order"]]
    require(sorted(order) == list(range(n)), "invalid search permutation")
    points = job["cuts"]
    require(integer(job["nodes"], 0) == len(job["actions"]), "node count mismatch")
    # Each path is a restricted growth word. All bin labels are interchangeable.
    todo = [()]
    even = not any(r[1::2])
    target_signature = signature(job["best"]["bins"], z, even)
    all_strict_or_tied = True
    witness_rows = {}
    for action in job["actions"]:
        require(todo, "extra instructions after covering the tree")
        a = integer(action)
        seq = todo.pop()
        if a == -1:
            require(len(seq) < n, "expanded a leaf")
            used = max(seq, default=-1)+1
            for label in reversed(range(min(k, used+1))):
                if seq.count(label) < cap:
                    todo.append(seq+(label,))
        else:
            require(0 <= a < len(points) and len(points[a]) == k, "bad cut index")
            if a not in witness_rows:
                witness_rows[a] = [values(x) for x in points[a]]
            chosen = [[] for _ in range(k)]
            for i, j in zip(order, seq):
                chosen[j].append(i)
            rows = witness_rows[a]
            left = order[len(seq):]
            avail = [row for row, bins in zip(rows, chosen) if len(bins) < cap]
            minimum = prod(rows[j][i] for j, bins in enumerate(chosen) for i in bins)
            minimum *= prod(min(row[i] for row in avail) for i in left)
            if minimum*S**k < wu*B**(2*n):
                minimum = assignment_minimum(rows, chosen, left, cap)
            require((g+1)*minimum*S**k >= g*wu*B**(2*n), "cut is insufficient")
            if minimum*S**k < wu*B**(2*n) and all_strict_or_tied:
                all_strict_or_tied = tied_completions(
                    chosen, left, cap, target_signature, z, even,
                    rows, values, B, S**k, wu*B**(2*n))
    status = "universal" if (g+1)*dl >= g*wu else ("partial" if todo else "covered")
    survivors = None
    peak = common_peak(job["best"]["bins"], z, B, even)
    exact = peak or (not todo and all_strict_or_tied)
    if "cover" in job:
        survivors, separated = check_cover(n, k, B, S, g, wu, job["whole"][2], job["cover"],
                                           values, target_signature, z, even)
        exact |= separated
        status = "subset-cover"
    if complete:
        require(status != "partial", "search frontier is nonempty")
    by_separation = (not exact and status != "partial" and
                     job["gap"] >= separation_gap(record["roots"], n, k))
    exact |= by_separation
    opt_lo = Fraction(1) if status == "partial" else max(Fraction(1), Fraction(g*wu, (g+1)*du))
    opt_hi = Fraction(wu, dl)
    if exact:
        opt_lo = max(opt_lo, Fraction(wl, du))
    if peak:
        opt_lo = opt_hi = Fraction(1)
    require(opt_lo <= opt_hi, "inconsistent objective bounds")
    return dict(status=status, degree=2*n, threads=k, survivors=survivors, nodes=job["nodes"],
                winner_proved=exact, common_maximum=peak, by_separation=by_separation,
                frontier=len(todo), optimal_squared=(opt_lo, opt_hi),
                achieved_squared=(max(Fraction(1), Fraction(wl, du)), Fraction(wu, dl)),
                unnormalized=(r[-1]*rl/S, r[-1]*ru/S),
                amplitude=(r[-1]*wl/S**k, r[-1]*wu/S**k),
                baselines=comparisons)


def read(path):
    def reject(token):
        raise ValueError("non-integral numeric token; use a rational string: "+token)

    def unique(items):
        result = dict(items)
        require(len(items) == len(result), "duplicate JSON key")
        if "$pqsp_hex" in result:
            token = result["$pqsp_hex"]
            require(len(result) == 1 and type(token) is str, "invalid tagged integer")
            n = int(token, 16)
            require(hex(n) == token and n.bit_length() > 2000, "noncanonical tagged integer")
            return n
        return result
    data = json.loads(Path(path).read_text(), parse_float=reject, parse_constant=reject,
                      object_pairs_hook=unique)
    require(data is not None, "null is not a valid input file")
    return data


def exact_text(q):
    """Exact rational output without changing Python's decimal digit limit."""
    try:
        return str(q)
    except ValueError:
        return f"{hex(q.numerator)}/{hex(q.denominator)}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+")
    parser.add_argument("--input", help="external polynomial as a JSON array")
    parser.add_argument("--threads", type=int)
    parser.add_argument("--complete", action="store_true")
    parser.add_argument("--winner", action="store_true", help="require an exact minimizer proof")
    parser.add_argument("--exact", action="store_true", help="print exact fractions")
    args = parser.parse_args()
    for path in args.files:
        report = check(read(path), read(args.input) if args.input is not None else None,
                       args.threads, args.complete)
        if args.winner:
            require(report["winner_proved"], "exact optimizer not established")
        show = exact_text if args.exact else lambda x: f"{float(x):.12g}"
        print(path, report["status"], "nodes", report["nodes"],
              "winner proved" if report["winner_proved"] else "interval only",
              "optimal K^2 between", " and ".join(map(show, report["optimal_squared"])),
              "(fractions)" if args.exact else "(rounded display)")


if __name__ == "__main__":
    main()
