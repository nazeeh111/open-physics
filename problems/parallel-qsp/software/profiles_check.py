#!/usr/bin/env python3
"""Independent multiplicity verifier. No imports from the producer or root solver."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, factorial, lcm, prod
from verify import coefficients, convolution, integer, read, require


def parse(items):
    require(type(items) is list and items, "expected types")
    triples = []
    for a, h, m in items:
        a, h = coefficients([a, h])
        require(h >= 0, "negative squared imaginary part")
        triples.append((a, h, integer(m, 1)))
    require(len({(x, h) for x, h, _ in triples}) == len(triples), "repeated type")
    return triples


def expand(types):
    out = [Q(1)]
    for x, h, m in types:
        for _ in range(m):
            out = convolution(out, [x*x+h, -2*x, Q(1)])
    return out


def trinomials(types):
    polys = []
    for x, h, _ in types:
        q = [x*x+h, -2*x, Q(1)]
        d = lcm(*(a.denominator for a in q))
        polys.append([int(d*a) for a in q])
    return polys


def slope(u, polys):
    # Direct logarithmic derivative with denominators cleared once per type.
    out = [0]*(2*sum(m > 0 for m in u))
    for i, m in enumerate(u):
        if m:
            a = [m*polys[i][1], 2*m*polys[i][2]]
            for j, n in enumerate(u):
                if i != j and n:
                    a = convolution(a, polys[j])
            out = [x+y for x, y in zip(a, out)]
    return out


def sample(u, t, B, polys):
    require(-B <= integer(t) <= B, "sampling outside interval")
    return prod((B*(a*B+b*t)+c*t*t)**m for (a, b, c), m in zip(polys, u) if m)


def enclose(u, B, polys):
    """Enclose in units B^(-2|u|) times the reciprocal content of the factors."""
    if not sum(u):
        return Q(1), Q(1)
    p = slope(u, polys)
    d = len(p)-1
    D = 2*sum(u)
    require(B > D**2, "insufficient grid")
    pending = [(0, B)]
    fixed, uncertain = set(), set()
    while pending:
        x, h = pending.pop()
        # Coefficients of B^d p((x+h*z)/B). Constant domination proves the sign.
        a = [h**j*sum(c*B**(d-i)*comb(i, j)*x**(i-j)
                       for i, c in enumerate(p) if i >= j) for j in range(d+1)]
        if abs(a[0]) >= sum(map(abs, a[1:])):
            fixed.add(x+h if a[0] >= 0 else x-h)
        elif h == 1:
            uncertain.add(x)
        else:
            pending.extend([(x-h//2, h//2), (x+h//2, h//2)])
    at = lambda t: sample(u, t, B, polys)
    lo = max(map(at, fixed), default=0)
    peak = max(map(at, uncertain), default=0)
    # A maximum in an unresolved interval is within 1/B of its center.
    return Q(max(lo, peak)), max(Q(lo), Q(B*peak, B-D**2))


def legal(counts, cap, lo):
    """All componentwise-bounded tuples of a possible total size."""
    if lo == sum(counts):
        yield counts
        return
    if cap == 1:
        if lo == 0:
            yield (0,)*len(counts)
        for i in range(len(counts)):
            yield (0,)*i+(1,)+(0,)*(len(counts)-i-1)
        return
    def visit(i, limit, partial):
        if i == len(counts):
            if cap-limit >= lo:
                yield partial
            return
        for a in range(min(limit, counts[i])+1):
            yield from visit(i+1, limit-a, partial+(a,))
    yield from visit(0, cap, ())


def lowest_two(counts, k, prices, sig):
    """Labelled DP retaining two distinct signatures, using the forced first block."""
    if k == 1:
        return [(prices[counts], (sig[counts],))]
    states = {u: [(v, (sig[u],))] for u, v in prices.items()}
    left_capacity = (sum(counts)+k-1)//k
    for i in range(1, k):
        out = {}
        for upper, candidates in states.items():
            remaining = tuple(a-b for a, b in zip(counts, upper))
            need = sum(remaining)-(k-i-1)*left_capacity
            for choice in (prices if i < k-1 else [remaining]):
                if sum(choice) < need or choice not in prices or any(x > t for x, t in zip(choice, remaining)):
                    continue
                total = tuple(x+y for x, y in zip(upper, choice))
                values = out.setdefault(total, [])
                for cost, prev in candidates:
                    item = (cost*prices[choice], tuple(sorted(prev+(sig[choice],))))
                    if len(values) == 2 and item >= values[-1]:
                        continue
                    values[:] = sorted([a for a in values if a[1] != item[1]]+[
                        min([item]+[a for a in values if a[1] == item[1]])])[:2]
        states = out
    return states[counts]


def height(types, n, cap, columns):
    """Gap bits for a compressed competitor and the proposed solution."""
    q = len(types)
    a = lcm(*(d.denominator for x, h, _ in types for d in (x, h)))
    L = max(int(a*(1+abs(x)+h)) for x, h, _ in types)
    J = factorial(2*cap)
    N = (2*q-1)**(len(set(columns))+min(len(columns), 2**q))
    return N*(1+2*n*(2*L*J-1).bit_length())


def check(doc, expected, threads, gap, polynomial=None):
    require(doc["format"] == "pqsp-counts-1", "bad format")
    types = parse(expected)
    require(parse(doc["types"]) == types, "external type mismatch")
    k = integer(doc["k"], 1)
    require(k == integer(threads, 1) and integer(doc["gap"], 1) == integer(gap, 1),
            "external width or gap mismatch")
    base = tuple(m for x, h, m in types)
    if polynomial is not None:
        p = coefficients(polynomial)
        require(p and p[-1] > 0 and [c/p[-1] for c in p] == expand(types),
                "polynomial mismatch")
    n = sum(base)
    cap = (n+k-1)//k
    B = 1 << integer(doc["bits"], 4)
    polys = trinomials(types)
    columns = [tuple(integer(v, 0) for v in u) for u in doc["allocation"]]
    require(len(columns) == k and all(len(v) == len(types) and sum(v) <= cap for v in columns)
            and tuple(map(sum, zip(*columns))) == base, "invalid partition")
    prices = {}
    for u, t in doc["samples"]:
        u = tuple(integer(i, 0) for i in u)
        require(u not in prices and len(u) == len(types) and sum(u) <= cap, "duplicate or bad bin")
        prices[u] = sample(u, t, B, polys)
    require(set(prices) == set(legal(base, cap, max(0, n-(k-1)*cap))), "missing bin sample")
    norms = {u: enclose(u, B, polys) for u in set(columns+[base])}
    full_lo, full_hi = norms[base]
    low, high = (prod(norms[u][j] for u in columns) for j in (0, 1))
    require(full_lo > 0 and low > 0, "zero lower witness")
    # B powers and all per-type coefficient denominators cancel in each full partition.
    winner = False
    if k >= n or k == 1:
        winner = True
        least = low
    else:
        locations = [(x, h) for x, h, m in types]
        mirrors = [locations.index((-x, h)) if (-x, h) in locations else -1
                   for x, h in locations]
        sig = {u: (u if -1 in mirrors else min(u, tuple(u[j] for j in mirrors)))
               for u in prices}
        choices = lowest_two(base, k, prices, sig)
        least = choices[0][0]
        selected = tuple(sorted(sig[u] for u in columns))
        winner = all(key == selected or price >= high for price, key in choices)
    g = 1 << gap
    bound = max(full_lo, least)
    require(g*high <= (g+1)*bound, "global gap failed")
    winner |= high <= full_lo or len(set(columns)) == 1
    if not winner:
        winner = gap >= height(types, n, cap, columns)
    bracket = max(Q(1), (low if winner else bound)/full_hi), high/full_lo
    require(0 < bracket[0] <= bracket[1] <= (1+Q(1, g))*bracket[0], "bracket too wide")
    return dict(bins=len(prices), exact=winner, squared=bracket,
                achieved=(max(Q(1), low/full_hi), high/full_lo))


def report(result, exact=False):
    from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
    from verify import exact_text
    def show(q, rounding):
        if exact:
            return exact_text(q)
        context = Context(prec=16, rounding=rounding)
        return str(context.divide(Decimal(q.numerator), Decimal(q.denominator)))
    a, b = result["squared"]
    print(result["bins"], "bin profiles, exact winner", result["exact"],
          "K^2 exact interval" if exact else "K^2 interval (rounded outward)",
          show(a, ROUND_FLOOR), show(b, ROUND_CEILING))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("types")
    p.add_argument("proof")
    p.add_argument("--threads", type=int, required=True)
    p.add_argument("--gap", type=int, required=True)
    p.add_argument("--polynomial")
    p.add_argument("--winner", action="store_true")
    p.add_argument("--exact", action="store_true", help="show exact fractions")
    a = p.parse_args()
    result = check(read(a.proof), read(a.types), a.threads, a.gap,
                   read(a.polynomial) if a.polynomial is not None else None)
    if a.winner:
        require(result["exact"], "exact winner not certified")
    report(result, a.exact)
