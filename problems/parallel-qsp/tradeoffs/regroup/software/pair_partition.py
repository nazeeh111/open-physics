"""Balanced packets for the two endpoint tests of a polynomial on [0,1].

A root occurrence is the tuple (a,b,c) of integers for (a+ib)/c, c > 0.
Pass a list of d*q occurrences. Packet entries are zero-based root indices.
The code uses exact rational arithmetic and no third-party packages.

The certificate concerns the two endpoint tests. It does not bound the
product of the two continuous factor norms. The denominator is the
continuous norm of the whole input polynomial.
"""
from collections import Counter
from fractions import Fraction
from math import prod


def check(condition, message):
    if not condition:
        raise ValueError(message)


def validate(roots, d):
    check(type(d) is int and d >= 2, "d must be an integer >= 2")
    check(len(roots) >= d and len(roots) % d == 0, "need d*q root occurrences")
    for z in roots:
        check(isinstance(z, (tuple, list)) and len(z) == 3
              and all(type(v) is int for v in z) and z[2] > 0,
              "root must be three integers (a,b,c) with c>0")


def value_sq(roots, u, v):
    """Value of |product_j(c_j*x-a_j-i*b_j)|^2 at x=u/v."""
    return Fraction(prod((c*u-a*v)**2+(b*v)**2 for a,b,c in roots),
                    v**(2*len(roots)))


def mesh_sq(roots, refinement=1):
    """L <= ||product_j(c_j*x-a_j-i*b_j)||^2 <= 4*L, with L returned.

    refinement >= 1 increases the sampling density and tightens the upper
    factor to (2*refinement/(2*refinement-1))^2. All mesh points are interior.
    """
    check(type(refinement) is int and refinement >= 1, "invalid refinement")
    m = 6 * refinement * len(roots)
    A = 4*m*m
    # Cross-multiply unreduced integers. Only the winning sample needs gcd.
    sites = tuple(Counter(tuple(z) for z in roots).items())
    top, bot = 0, 1
    for i in range(1, 2*m, 2):
        B = i*i
        v = A+B
        den = v**(2*len(roots))
        for u in (A,B):
            num = prod(((c*u-a*v)**2 + (b*v)**2)**k for (a,b,c),k in sites)
            if num*bot > top*den:
                top,bot = num,den
    check(top > 0, "empty or degenerate polynomial")
    return Fraction(top,bot)


def perturb(roots):
    n = len(roots)
    R = n * (144*n*n+1)
    return [(-1,0,R) if a == b == 0 else (R+1,0,R) if a == c and b == 0
            else (a,b,c) for a,b,c in roots]


def clip_side(values, budget):
    """Clip descending squared ratios >1 with loss near budget (multiplicative).

    The cap is rounded down. Its relative error factor is at most 1+1/n.
    Return the clipped ratios. Ratios <= 1 are unchanged.
    """
    n = len(values)
    if budget == 1:
        return list(values)
    check(budget > 1, "clipping budget < 1")
    positive = [v for v in values if v > 1]
    if prod(positive) <= budget:
        return [min(v, 1) for v in values]

    total = Fraction(1)
    for k, value in enumerate(positive, 1):
        total *= value
        following = positive[k] if k < len(positive) else Fraction(1)
        if total >= budget * following**k:
            break
    target = total / budget
    # Exact cap = target**(1/k). Find a lower power of two to within 4.
    a, b = target.numerator, target.denominator
    shift = max(0, (a.bit_length()-b.bit_length()-1)//k)
    unit = 1 << shift
    lo, hi = n, 4*n
    right = a * n**k
    while hi - lo > 1:
        mid = (lo + hi)//2
        if (unit*mid)**k * b <= right:
            lo = mid
        else:
            hi = mid
    cap = Fraction(lo*unit,n)
    check(cap**k <= target <= (cap * Fraction(n+1,n))**k,
          "cap failed its rational enclosure")
    return [min(v, cap) for v in values]


def clipped_rows(roots, d):
    n = len(roots)
    safe = perturb(roots)
    left = [a*a + b*b for a,b,c in safe]
    right = [(c-a)**2+b*b for a,b,c in safe]
    ratios = [Fraction(y,x) for x,y in zip(left,right)]
    ordered = sorted(range(n), key=ratios.__getitem__, reverse=True)
    data = [ratios[i] for i in ordered]
    norm_upper_sq = 4 * mesh_sq(safe)
    plus = clip_side(data, norm_upper_sq / prod(left))
    minus = clip_side([1/v for v in reversed(data)], norm_upper_sq / prod(right))
    # Use the clipped side of each ratio exactly once.
    clipped = [Fraction(plus[i]) if v >= 1 else 1/Fraction(minus[-1-i])
               for i,v in enumerate(data)]
    check(all(u >= v for u,v in zip(clipped,clipped[1:])), "unordered clipping")
    return [list(zip(ordered[j:j+d],clipped[j:j+d])) for j in range(0,n,d)]


def assign(roots, d):
    """Return one d-packet partition supporting every binary selection size."""
    validate(roots, d)
    n = len(roots)
    if n == d:
        return [[j] for j in range(n)]
    if n == 2*d:
        # Exact pairing uses the *original* ratios. A finite perturbation
        # can reverse their order when a second root lies very near zero.
        def original(i):
            a, b, c = roots[i]
            u, v = a*a+b*b, (c-a)**2+b*b
            return (u == 0, Fraction(v, u) if u else Fraction(0))
        order = sorted(range(n), key=original, reverse=True)
        return [[order[i], order[-1-i]] for i in range(d)]
    left = next((i for i,(a,b,c) in enumerate(roots) if a == b == 0), None)
    right = next((i for i,(a,b,c) in enumerate(roots) if a == c and b == 0), None)
    if left is not None and right is not None:
        # One packet can vanish at both prescribed tests.
        order = [left, right]+[i for i in range(n) if i not in (left,right)]
        q = n//d
        return [order[i:i+q] for i in range(0,n,q)]
    rows = clipped_rows(roots, d)
    packets, R = [], []
    for (i,x),(j,y) in zip(rows[0], reversed(rows[-1])):
        packets.append([i,j])
        R.append(x*y)
    interior = [[] for _ in range(d)]
    loads = [Fraction(1)]*d
    for row in rows[1:-1]:
        for label,(i,v) in zip(sorted(range(d), key=loads.__getitem__), row):
            loads[label] *= v
            interior[label].append(i)
    for i,j in zip(sorted(range(d), key=R.__getitem__),
                   sorted(range(d), key=loads.__getitem__, reverse=True)):
        packets[i].extend(interior[j])
    return packets


def endpoint_products_sq(roots, packets):
    """Exact maximum squared numerator in each size for both orientations."""
    d = len(packets)
    validate(roots, d)
    check(all(len(group) == len(roots)//d for group in packets),
          "unequal packet sizes")
    indices = [i for group in packets for i in group]
    check(all(type(i) is int for i in indices)
          and sorted(indices) == list(range(len(roots))), "invalid index partition")
    pairs = []
    for group in packets:
        selected = [roots[j] for j in group]
        x, y = value_sq(selected,0,1), value_sq(selected,1,1)
        if x == y == 0:
            return [Fraction(0)]*(d//2)
        pairs.append((x,y))
    pairs.sort(key=lambda pair: (pair[0] == 0,
               pair[1]/pair[0] if pair[0] else Fraction(0)), reverse=True)
    suffix = [Fraction(1)]
    for x,y in reversed(pairs):
        suffix.append(x*suffix[-1])
    prefix = [Fraction(1)]
    for x,y in pairs:
        prefix.append(y*prefix[-1])
    return [max(prefix[p]*suffix[d-p], prefix[d-p]*suffix[p])
            for p in range(1,d//2+1)]


def certificate(roots, packets, refinement=1):
    """One pair of rational bounds on max_{|S|=p} C_S^2 per p=1,...,d//2."""
    maximum = endpoint_products_sq(roots, packets)
    lower_norm_sq = mesh_sq(roots, refinement)
    ratio = Fraction(2*refinement, 2*refinement-1)**2
    return [(v/(ratio*lower_norm_sq), v/lower_norm_sq) for v in maximum]


def improve(roots, packets, max_rounds=8):
    """Optional exact exchange descent for small instances.

    Every accepted exchange improves at least one selection size and
    never increases the worst endpoint score at any size. Up to max_rounds
    passes over all interpacket exchanges are evaluated.
    """
    check(type(max_rounds) is int and max_rounds >= 0,"invalid round count")
    current = [list(group) for group in packets]
    values = endpoint_products_sq(roots,current)
    for _ in range(max_rounds):
        choice = None
        best = values
        for i,first in enumerate(current):
            for j in range(i+1,len(current)):
                second = current[j]
                for a in range(len(first)):
                    for b in range(len(second)):
                        first[a],second[b] = second[b],first[a]
                        candidate = endpoint_products_sq(roots,current)
                        first[a],second[b] = second[b],first[a]
                        if candidate < best and all(x<=y for x,y in zip(candidate,values)):
                            choice = i,j,a,b
                            best = candidate
        if choice is None:
            break
        i,j,a,b = choice
        current[i][a],current[j][b] = current[j][b],current[i][a]
        values = best
    return current
