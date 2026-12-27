"""Reconstructed baselines. See PRIOR.md for the conventions and sources."""
from collections import Counter, defaultdict
from math import prod
from poly import Q, T, add, mul, require, scale, to_cheb, power, trim, product


def cheng(a, points, k):
    """Reconstruct the numerical pair order and cyclic assignment, if usable.

    Input a is already the high part. The notebook's descending coefficient
    input would consist of a reversed with k trailing zeros. Match its
    proposed pairs to our exact objects before certifying any cost.
    """
    import numpy as np
    if len(a) <= 1:
        return "constant", None
    z = np.roots([float(Q(x, a[-1])) for x in a[::-1]])
    reals = sorted(float(x.real) for x in z if not x.imag)
    if any(v % 2 for v in Counter(reals).values()):
        return "odd-real", None
    pairs = [complex(x, 0) for x in reals[::2]]
    nonreal = [complex(x.real, abs(x.imag)) for x in z if x.imag]
    pairs += [x for x, y in zip(nonreal[::2], nonreal[1::2]) if x == y]
    if len(pairs) != len(points):
        return "missing-pair", None
    free = set(range(len(points)))
    exact = [complex(float(x), float(y)) for x, y, _ in points]
    ids = []
    for p in pairs:
        d, i = min((abs(p-exact[j]), j) for j in free)
        if d > 1e-6*(1+abs(p)):
            return "unmatched", None
        if any(j != i and exact[j] != exact[i] and abs(p-exact[j]) <= 4*d for j in free):
            return "ambiguous", None
        ids.append(i)
        free.remove(i)
    return "matched", sorted(sorted(ids[j::k]) for j in range(k))


def appendix(a, k):
    """Martyn et al., Appendix E, on an even high part.

    Apply the product-to-sum reduction in descending order. Expand T_2k
    as powers of the carrier and merge *identical* commutative words.
    f is the resulting degree per thread using the Appendix placement.
    """
    c = to_cheb(a)
    if any(c[1::2]):
        return None
    terms, depth = defaultdict(Q), {}
    for j in reversed(range(len(c)//2+1)):
        w = c[2*j]
        if not w:
            continue
        m, r = divmod(j, k)
        if m and r:
            c[2*(m*k-r)] -= w
            w *= 2
        carrier = T(2*k)[::2] if m else [1]
        tail = [-1, 2] if r else [1]
        for s, u in enumerate(carrier):
            for t, v in enumerate(tail):
                word = tuple(sorted([m]*s+[r]*t))
                terms[word] += u*v*w
                depth[word] = max(depth.get(word, 0), m*bool(s)+r*bool(t))
    terms = {key: w for key, w in terms.items() if w}
    upper = max(depth[t] for t in terms)
    return {"kind": "appendix", "depth": upper, "bound": sum(map(abs, terms.values())),
            "terms": [[list(key), w] for key, w in sorted(terms.items())]}

