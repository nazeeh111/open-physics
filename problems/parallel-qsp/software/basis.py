"""Same-observable decompositions and exact signed Chebyshev dictionary optimization."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, isqrt, lcm, prod

from cases import cheb
from pricing import separate

WEIGHT = 1 << 24


def laurent(poly):
    """Coefficient of z^(2j) after x=(z+z^-1)/2, for j>=0."""
    if any(poly[1::2]):
        raise ValueError("even polynomial required")
    top = len(poly)//2
    return [sum(Q(poly[2*i])*Q(comb(2*i, i-j), 4**i) for i in range(j, top+1))
            for j in range(top+1)]


def reflect(poly, k):
    """Degree-tight construction of the Chebyshev norm comparison."""
    a = laurent(poly)
    c = [a[0]]+[2*x for x in a[1:]]
    m = max(1, (len(a)-1+k-1)//k)
    out = defaultdict(Q)
    for i in range(len(c)-1, -1, -1):
        if not c[i]:
            continue
        q, r = divmod(i, m)
        value = c[i]
        if q and r:
            c[q*m-r] -= value
            value *= 2
        for j, t in enumerate(cheb(2*q)[::2]):
            word = (m,)*j
            if r:
                out[word] -= value*t
                out[(r,)+word] += 2*value*t
            else:
                out[word] += value*t
    return {w: a for w, a in sorted(out.items()) if a}


def appendix(poly, k):
    """Expand T_{2ak+2b} downward by the product identity. Combine equal words."""
    c = laurent(poly)
    c = [c[0]]+[2*x for x in c[1:]]
    out = defaultdict(Q)
    coeff = cheb(2*k)[::2]
    for i in range(len(c)-1, -1, -1):
        if not c[i]:
            continue
        a, b = divmod(i, k)
        value = c[i]
        if not a:
            if b:
                out[(b,)] += 2*value
                out[()] -= value
            else:
                out[()] += value
            continue
        if b:
            c[a*k-b] -= value
            value *= 2
        for j, t in enumerate(coeff):
            key = (a,)*j
            if b:
                out[key] -= value*t
                out[tuple(sorted(key+(b,)))] += 2*value*t
            else:
                out[key] += value*t
    return {w: a for w, a in sorted(out.items()) if a}


@lru_cache(maxsize=65536)
def makespan(word, k):
    """Minimum possible maximum per-thread degree by exhaustive load DP."""
    if len(word) <= k:
        return max(word, default=0)
    if not word or max(word) == 1:
        return (len(word)+k-1)//k
    if k == 2:
        reachable = 1
        for i in word:
            reachable |= reachable << i
        s = sum(word)
        return s-((reachable & ((1 << (s//2+1))-1)).bit_length()-1)
    if k == 1:
        return sum(word)
    states = {(0,)*k}
    for x in reversed(word):
        states = {tuple(sorted(a[:j]+(v+x,)+a[j+1:]))
                  for a in states for j, v in enumerate(a) if not j or a[j-1] != v}
    return min(a[-1] for a in states)


def partitions(n, least=1):
    if not n:
        yield ()
    for j in range(least, n+1):
        if n == j or n >= 2*j:
            for tail in partitions(n-j, j):
                yield (j,)+tail


def dictionary(d, k, depth):
    """Seed columns. Pricing later includes every packable word.

    The additional words include all products through total degree min(k*depth, 20)
    in the unsquared factors, every squared monomial and the Appendix E patterns.
    """
    words = set()
    for j in range(k+1):
        words.update(combinations_with_replacement(range(1, depth+1), j))
    for j in range(min(k*depth, 20)+1):
        words.update(partitions(j))
    words.update((1,)*j for j in range(k*depth+1))
    for a in range(1, d//k+1):
        for b in range(1, k):
            for j in range(1, k+1):
                words.add(tuple(sorted((a,)*j+(b,))))
    return sorted((w for w in words if makespan(w, k) <= depth),
                  key=lambda w: (sum(w), w))


def column(word):
    """Nonnegative integer Laurent numerator. Common divisor is 4^len(word)."""
    v = {0: 1}
    for j in word:
        nxt = defaultdict(int)
        for i, a in v.items():
            nxt[i-j] += a
            nxt[i] += 2*a
            nxt[i+j] += a
        v = nxt
    return [(j, a) for j, a in v.items() if j >= 0]


def price(word, k, weighted):
    return isqrt((1+makespan(word, k))*WEIGHT**2) if weighted else 1


def optimize(poly, k, depth, weighted=False, *, serial_cap=False, adaptive=False):
    """Signed revised simplex with exact fraction-free pivots and lexicographic RHS."""
    d = len(poly)//2
    if k < 1 or depth < 0 or not poly:
        raise ValueError("nonempty polynomial, positive threads and nonnegative depth required")
    if d == 0:
        a = Q(poly[0])
        sign = int(a > 0)-int(a < 0)
        return ({(): a} if a else {}), [Q(sign*price((), k, weighted))]+[Q(0)]*(k*depth)
    if depth*k < d:
        raise ValueError("insufficient dictionary degree")
    b = laurent(poly)+[Q(0)]*(depth*k-d)
    m = len(b)
    den = lcm(*(v.denominator for v in b))
    rhs = [int(v*den) for v in b]
    if adaptive and serial_cap:
        raise ValueError("adaptive pivots are for parallel words")
    if adaptive:
        # A short basis for even responses in the doubled angle. One
        # packable word for every Laurent degree suffices to start.
        words = []
        for i in range(m):
            a, b = divmod(i, 2)
            w = (1,)*b+(2,)*a
            if makespan(w, k) > depth:
                q, r = divmod(i, depth)
                w = ((r,) if r else ())+q*(depth,)
            words.append(w)
    elif serial_cap:
        if k != 2:
            raise ValueError("serial mixture is defined here for two bins")
        # Price all longer words on demand, even at small depths.
        words = [w for j in range(3)
                 for w in combinations_with_replacement(range(1,depth+1), j)]
        words.extend((1,)*j for j in range(3,2*depth+1))
    else:
        words = dictionary(d, k, depth)
    if not weighted and not any(poly[:-1]) and poly[-1] > 0:
        # Evaluation at x=1 is a dual certificate for a single monomial.
        return {(1,)*d: Q(poly[-1])}, [Q(1)]+[Q(2)]*(m-1)
    cols = [column(w) for w in words]
    cost = [4**len(w)*price(w, k, weighted) for w in words]
    divisors = [4**len(w) for w in words]
    if serial_cap:
        # A negative singleton (-r,) names the serial T_r response.
        # The nonnegative Laurent coordinates of T_(2j+1)(x)/x alternate.
        for r in range(1, depth+1, 2):
            words.append((-r,))
            j = r//2
            cols.append([(i, (-1)**(j-i)) for i in range(j+1)])
            divisors.append(1)
            cost.append(isqrt((1+r)*WEIGHT**2) if weighted else 1)
    # Triangular starting basis, diagonal ones in unscaled Laurent coordinates.
    base = []
    for i in range(m):
        q, r = divmod(i, depth)
        base.append(i if adaptive else words.index(((r,) if r else ())+q*(depth,)))
    inv = [[int(i == j) for j in range(m)] for i in range(m)]
    for i, t in enumerate(base):
        for j, x in cols[t]:
            if j < i:
                for l in range(i):
                    inv[l][i] -= x*inv[l][j]
    det = 1

    def sign(i):
        val = val0[i] or next(x for x in inv[i] if x)
        return 1 if val > 0 else -1

    for _ in range(30000 if adaptive else 5000):
        val0 = [sum(a*b for a, b in zip(row, rhs)) for row in inv]
        w = [cost[t]*sign(i) for i, t in enumerate(base)]
        y = [sum(u*v for u, v in zip(w, col)) for col in zip(*inv)]
        enter, numer, denom = None, 1, 1
        if adaptive:
            # Score a violated word by the possible objective decrease
            # along its pivot. A zero basic numerator gets weight one as
            # a tie-breaking surrogate. The actual ratio test remains exact.
            distances = [abs(v) or 1 for v in val0]
            order = sorted(range(m), key=lambda i: distances[i]*cost[base[i]])
            numer = 0
        for j, (col, c) in enumerate(zip(cols, cost)):
            dot = sum(a*y[l] for l, a in col)
            if abs(dot) <= det*c:
                continue
            s = 1 if dot > 0 else -1
            if not adaptive:
                if abs(dot)*denom > numer*det*c:
                    enter, direction, numer, denom = j, s, abs(dot), det*c
                continue
            gap, bn, bd = abs(dot)-det*c, 1, 0
            for i in order:
                h = sum(inv[i][l]*a for l, a in col)
                if s*h*sign(i) > 0 and abs(h)*bn > bd*distances[i]:
                    bn, bd = distances[i], abs(h)
                    # Adding rows can only decrease the score.
                    if gap*bn*denom <= numer*bd:
                        break
            else:
                if not bd:
                    raise ArithmeticError("violated column without a leaving row")
                enter, direction, numer, denom = j, s, gap*bn, bd
        if enter is None:
            support = {words[j]: Q(val0[i]*divisors[j], den*det)
                       for i, j in enumerate(base) if val0[i]}
            dual = [Q(a, det) for a in y]
            if adaptive or k*depth > 20 or serial_cap:
                # A signed endpoint functional can sometimes certify all degrees.
                if not weighted and not serial_cap:
                    norm = sum(map(abs, support.values()))
                    at_one, at_zero = sum(poly), poly[0]
                    if abs(at_zero)+abs(at_one-at_zero) == norm:
                        u = 1 if at_zero >= 0 else -1
                        v = 1 if at_one >= at_zero else -1
                        return support, [Q(u)]+[Q(2*((u-v)*(-1)**j+v)) for j in range(1, m)]
                more, _ = separate(dual, k, depth, WEIGHT if weighted else 1, makespan)
                if more:
                    for word in more:
                        if word in words:
                            raise ArithmeticError("inconsistent pricing")
                        words.append(word)
                        cols.append(column(word))
                        divisors.append(4**len(word))
                        cost.append(4**len(word)*price(word, k, weighted))
                    continue
            return support, dual
        pivot = [sum(row[i]*x for i, x in cols[enter]) for row in inv]
        candidates = [i for i, v in enumerate(pivot) if direction*v*sign(i) > 0]
        ratios = {i: Q(val0[i], direction*pivot[i]) for i in candidates}
        best = min(ratios.values())
        ties = [i for i, x in ratios.items() if x == best]
        leaving = ties[0] if len(ties) == 1 else min(ties, key=lambda i:
            tuple(Q(a, direction*pivot[i]) for a in inv[i]))
        p = pivot[leaving]
        orientation = 1 if p > 0 else -1
        row = inv[leaving]
        for i in range(m):
            if i == leaving:
                inv[i] = [orientation*x for x in row]
            else:
                inv[i] = [orientation*(p*x-pivot[i]*v)//det for x, v in zip(inv[i], row)]
        det = abs(p)
        base[leaving] = enter
    raise ArithmeticError("simplex pivot limit")


def certificate(poly, k, depth, weighted, *, adaptive=False):
    support, y = optimize(poly, k, depth, weighted, adaptive=adaptive)
    return dict(depth=depth, weighted=weighted,
                coefficients=[[list(w), str(a)] for w, a in sorted(support.items())],
                dual=list(map(str, y)))


def reprice(poly, k, depth, weighted, previous):
    """Refit a verified active set and check the resulting certificate.

    Independent control inputs can share a dual. A rank defect, inconsistency
    or change of sign asks the caller to solve afresh.
    """
    from basis_check import verify_lp
    words = [tuple(w) for w, _ in previous["coefficients"]]
    m = k*depth+1
    target = laurent(poly)
    if len(target) > m or len(words) > m:
        return None
    a = [[Q(0)]*len(words)+[target[r] if r < len(target) else Q(0)] for r in range(m)]
    for j, w in enumerate(words):
        for r, t in column(w):
            a[r][j] = Q(t)
    for i in range(len(words)):
        p = next((j for j in range(i, m) if a[j][i]), None)
        if p is None:
            return None
        a[i], a[p] = a[p], a[i]
        a[i] = [t/a[i][i] for t in a[i]]
        for j in range(m):
            if i != j and a[j][i]:
                a[j] = [u-a[j][i]*v for u, v in zip(a[j], a[i])]
    if any(row[-1] for row in a[len(words):]):
        return None
    data = []
    for j, w in enumerate(words):
        c = a[j][-1]*4**len(w)
        if c*Q(previous["coefficients"][j][1]) < 0:
            return None
        if c:
            data.append([list(w), str(c)])
    proof = dict(previous, coefficients=data)
    verify_lp(poly, k, depth, weighted, proof)
    return proof
