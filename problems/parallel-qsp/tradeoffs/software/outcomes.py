"""Compilers for the scalar all-outcome experiment and two signed alternatives.

The output is rational. A local sign row encodes a conditional probability
(1 + g/bound)/2. Its exact degree is the required probability degree.
"""
from math import comb
from fractions import Fraction as Q
from collections import defaultdict
from poly import (T, add, evaluate, from_cheb, mul, norm, power, require, scale,
                  sub, to_cheb, trim, upward)


def scores(order, trials):
    """Bernstein coefficients of T_order(2p-1) elevated to degree trials."""
    require(0 <= order <= trials, "not enough coin slots")
    return [Q(sum((-1)**(order-i)*comb(2*order, 2*i)*comb(trials-order, j-i)
                  for i in range(max(0, j+order-trials), min(order, j)+1)),
              comb(trials, j)) for j in range(trials+1)]


def bernstein_series(c, trials):
    a = [0]*(trials+1)
    for i, x in enumerate(c):
        if x:
            a = [t+x*y for t, y in zip(a, scores(i, trials))]
    return a


def fejer(c, q):
    """Split a real cosine series into signed-index Fejér windows.

    Use frequency:coefficient maps so a reflection can keep track of the
    sign of a residual frequency at the last step.
    """
    windows = defaultdict(dict)
    for n, x in enumerate(c):
        if not x:
            continue
        j, i = divmod(n, q)
        windows[j][n] = x*Q(q-i, q)
        if i:
            windows[j+1][n] = x*Q(i, q)
    return windows


def real_packet(v):
    c = [0]*(max(map(abs, v), default=0)+1)
    for n, x in v.items():
        c[abs(n)] += x
    return from_cheb(c)


def fold(f, k, q):
    """Exact sum T_{m q} G_m, with m≤2k-2 and deg G_m≤2q."""
    parts = defaultdict(lambda: [0])
    for j, v in fejer(to_cheb(f), q).items():
        sign = 1
        while j > 1 and k > 1:
            m = min(j-1, 2*k-2)
            g = real_packet({n-m*q: x for n, x in v.items()})
            require(len(g) <= 2*q+1, "packet support")
            parts[m] = add(parts[m], scale(g, 2*sign))
            v = {2*m*q-n: x for n, x in v.items()}
            sign, j = -sign, 2*m-j
        g = real_packet(v)
        require(len(g) <= 2*q+1, "residual support")
        parts[0] = add(parts[0], scale(g, sign))
    return {m: g for m, g in parts.items() if any(g)}


def row(p, bits):
    _, u, x, tree = norm(p, bits)
    b = min(upward(u, bits+10), sum(map(abs, to_cheb(p))))
    # Keep the proof tree even when the elementary coefficient bound wins.
    return {"polynomial": p, "bound": b, "witness": [x, tree]}


def grouped(parts):
    """Use the identity T_{2m+1}=2 T_1 T_{2m}−T_{2m−1}."""
    a = dict(parts)
    for m in reversed(range(3, max(parts, default=0)+1, 2)):
        if m in a:
            a[m-2] = sub(a.get(m-2, [0]), a[m])
            a[m] = scale(a[m], 2)
    return {m: p for m, p in a.items() if any(p)}


def _plan(a, k, q, bits, elevate):
    recipes = []
    for m, g in sorted(grouped(fold(a, k, q)).items()):
        odd, order = m % 2, m//2
        trials = k-1-odd if elevate and order else order
        require(trials >= order, "carrier overflow")
        coefficients = scores(order, trials)
        local = row(g, bits)
        recipes.append(dict(local=local, odd=odd, trials=trials, table=coefficients))
    return recipes


def amplitude(recipes):
    return sum((r["local"]["bound"] if r["local"] else 1)*max(map(abs, r["table"]))
               for r in recipes)


def compile_plan(a, k, q, bits=26):
    """Select the least certified range from several exact constructions."""
    c = to_cheb(a)
    alt = {}
    # A single repeated coin can encode an entire composition.
    for step in range(1, 2*q+1):
        if len(c)-1 <= k*step and all(not x or not (i % step) for i, x in enumerate(c)):
            table = bernstein_series(c[::step], k)
            alt["count-"+str(step)] = [dict(local=None, odd=0, trials=k, table=table,
                                             step=step)]
    if len(a)-1 <= 2*q:
        alt["one"] = [dict(local=row(a, bits), odd=0, trials=0, table=[1])]
    for elevate in (False, True):
        name = "fold-elevated" if elevate else "fold"
        alt[name] = _plan(a, k, q, bits, elevate)
    costs = {name: amplitude(v) for name, v in alt.items()}
    method = min(costs, key=costs.get)
    return {"kind": "effects", "method": method, "rows": alt[method],
            "bound": costs[method], "estimates": costs}


def small_squares(g, q, bits):
    """Polarize the local packet. Each yield is weight, bounded polynomial."""
    p = (q+1)//2
    for j, v in fejer(to_cheb(g), p).items():
        if j <= 1:
            pairs = [(1, [1], real_packet(v))]
        else:
            c = p if j == 2 else q
            u = real_packet({n-c: x for n, x in v.items()})
            w = real_packet({2*c-n: x for n, x in v.items()})
            pairs = [(2, T(c), u), (-1, [1], w)]
        for wt, a, b in pairs:
            if not any(b):
                continue
            require(max(len(a), len(b)) <= q+1, "local square degree")
            r = row(b, bits)["bound"]
            for sign in (1, -1):
                f = scale(add(a, scale(b, sign/Q(r))), Q(1, 2))
                if any(f):
                    yield wt*sign*r, f


def square_plan(a, k, q, bits=23):
    """A signed mixture of genuine squared moduli.

    Coalesce identical real products and certify each final polynomial.
    This path never assumes that 1−T_q² is globally nonnegative.
    """
    collected = defaultdict(Q)
    for m, g in fold(a, k, q).items():
        for weight, f in small_squares(g, q, bits):
            for j, coeff in enumerate(T(m)):
                if not coeff:
                    continue
                base = [tuple(f)]+[T(q)]*(j//2)
                for sg in ((1, -1) if j % 2 else (1,)):
                    fs = list(base)
                    if j % 2:
                        fs.append(tuple(scale(add([1], scale(T(q), sg)), Q(1, 2))))
                    require(len(fs) <= k, "too many factors")
                    if all(any(p) for p in fs):
                        key = tuple(sorted(p for p in fs if p != (1,)))
                        collected[key] += weight*coeff*sg
    lookup, entries = {}, []
    for key, a0 in collected.items():
        if not a0:
            continue
        ids = []
        for p in key:
            if p not in lookup:
                lookup[p] = len(lookup)
            ids.append(lookup[p])
        entries.append({"factors": ids, "weight": a0})
    fs = [row(list(p), bits) for p in lookup]
    bound = Q(0)
    for term in entries:
        size = abs(term["weight"])
        for j in term["factors"]:
            size *= fs[j]["bound"]**2
        bound += size
    return {"kind": "squares", "terms": entries, "factors": fs, "bound": bound}

