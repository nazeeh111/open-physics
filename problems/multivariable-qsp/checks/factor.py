"""Absolute factorization over the algebraic numbers. See the paper's appendix.

Sparse polynomials have exponent tuples as keys. Use lexicographic leading
terms with coordinate 0 most significant. No substitution is accepted on
faith. Each split and the final multiplicities are multiplied back exactly.
"""
from itertools import product
from math import comb

from algebraic import A, roots_squarefree

ONE, ZERO = A(1), A(0)


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def minus(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def inc(p, e, a):
    if not a:
        return
    if e in p:
        a = p[e]+a
    if a:
        p[e] = a
    else:
        del p[e]


def axpy(p, c, q):
    if c:
        for e, b in q.items():
            inc(p, e, c*b)


def scaled(p, c):
    return {e: a*c for e, a in p.items()} if c else {}


def difference(p, q):
    out = p.copy()
    axpy(out, -1, q)
    return out


def shifted(p, v):
    return {plus(e, v): a for e, a in p.items()}


def multiply(p, q):
    out = {}
    for e, a in p.items():
        for d, b in q.items():
            inc(out, plus(e, d), a*b)
    return out


def bar(p):
    return {e: a.conjugate() for e, a in p.items()}


def monic(f):
    return scaled(f, ONE/f[max(f)])


def derivative(f, j):
    return {e[:j]+(e[j]-1,)+e[j+1:]: e[j]*a for e, a in f.items() if e[j]}


def divide(p, f):
    """Single-divisor division, valid for nonnegative exponents."""
    lead = max(f)
    lc = f[lead]
    cur, quo, rem = p.copy(), {}, {}
    while cur:
        e = max(cur)
        power = minus(e, lead)
        if min(power) < 0:
            rem[e] = cur.pop(e)
        else:
            c = cur[e]/lc
            quo[power] = c
            for k, a in f.items():
                inc(cur, plus(k, power), -c*a)
    return quo, rem


def quotient(p, f):
    q, r = divide(p, f)
    if r:
        raise ArithmeticError('inexact polynomial division')
    return q


def homogeneous(n, m):
    if m == 1:
        yield (n,)
    else:
        for k in range(n+1):
            for e in homogeneous(n-k, m-1):
                yield (k,)+e


def basis(d, m):
    for k in range(d+1):
        yield from homogeneous(k, m)


def kernel(columns):
    """Incremental elimination. Yield a basis of relations, in column order."""
    pivots = {}
    for key, col in columns:
        w, rel = col.copy(), {key: ONE}
        while w:
            k = max(w)
            if k not in pivots:
                z = ONE/w[k]
                pivots[k] = (scaled(w, z), scaled(rel, z))
                break
            a, b = pivots[k]
            c = -w[k]
            axpy(w, c, a)
            axpy(rel, c, b)
        else:
            yield rel


def annihilator(f, g):
    """First nonzero monic B with f dividing B*g equals f/gcd(f,g)."""
    r, m = max(f)[0], len(max(f))
    b = next(kernel((e, divide(shifted(g, e), f)[1]) for e in basis(r, m)))
    return monic(b)


def shear(f, u):
    """Substitute x_0=t, x_j=z_j+u_j*t for j>0."""
    p = f
    for j, v in enumerate(u, 1):
        if v == 0:
            continue
        out = {}
        for e, a in p.items():
            for k in range(e[j]+1):
                b = (e[0]+k,) + e[1:j] + (e[j]-k,) + e[j+1:]
                inc(out, b, a*(comb(e[j], k)*v**k))
        p = out
    return p


def separating_direction(f):
    d = max(map(sum, f))
    m = len(max(f))
    top = [(e, a) for e, a in f.items() if sum(e) == d]
    for u in product(range(d+1), repeat=m-1):
        value = ZERO
        for e, a in top:
            for v, k in zip(u, e[1:], strict=True):
                a = a*(v**k)
            value += a
        if value:
            return u
    raise ArithmeticError('nonzero top form vanished on the interpolation grid')


def residue_space(f):
    """Numerators g for which g/f_t is constant on each absolute component."""
    r, m = max(f)[0], len(max(f))
    ft = derivative(f, 0)
    ftt = derivative(ft, 0)
    aa = multiply(ft, ft)
    equations = []
    for j in range(1, m):
        fj = derivative(f, j)
        bb = multiply(ft, fj)
        cc = difference(multiply(fj, ftt), multiply(ft, derivative(fj, 0)))
        equations.append((j, bb, cc))

    def column(e):
        result = {}
        for j, bb, cc in equations:
            p = shifted(cc, e)
            if e[j]:
                b = e[:j]+(e[j]-1,)+e[j+1:]
                axpy(p, e[j], shifted(aa, b))
            if e[0]:
                b = (e[0]-1,)+e[1:]
                axpy(p, -e[0], shifted(bb, b))
            result.update({(j,)+k: c for k, c in divide(p, f)[1].items()})
        return result

    return list(kernel((e, column(e)) for e in basis(r-1, m)))


def split_squarefree(f):
    """f monic in t with deg_t = total degree and no repeated factors."""
    r, m = max(f)[0], len(max(f))
    if r == 1:
        return [f]
    if m == 1:
        roots = roots_squarefree([f.get((j,), ZERO) for j in range(r+1)])
        # Order inverse pairs together to limit temporary field degrees.
        ordered = []
        while roots:
            x = roots.pop(0)
            ordered.append(x)
            if x:
                inv = 1/x
                if inv in roots:
                    ordered.append(roots.pop(roots.index(inv)))
        return [{(1,): ONE, **({(0,): -a} if a else {})} for a in ordered]
    space = residue_space(f)
    k = len(space)
    if k == 1:
        return [f]
    if not 2 <= k <= r:
        raise ArithmeticError('impossible dimension of residue space')
    ft = derivative(f, 0)
    g = next(p for p in space if monic(p) != monic(ft))

    def modmul(p, q):
        return divide(multiply(p, q), f)[1]

    one = {(0,)*m: ONE}
    a, b = [one], [one]
    for _ in range(k):
        a.append(modmul(a[-1], g))
        b.append(modmul(b[-1], ft))
    rel = next(kernel((j, modmul(a[j], b[k-j])) for j in range(k+1)))
    values = roots_squarefree([rel.get(j, ZERO) for j in range(max(rel)+1)])
    if not 2 <= len(values) <= k:
        raise ArithmeticError('failed to separate residue values')
    fac, check = [], one
    for value in values:
        cofactor = annihilator(f, difference(g, scaled(ft, value)))
        part = quotient(f, cofactor)
        if not 0 < max(part)[0] < r:
            raise ArithmeticError('split did not reduce degree')
        check = multiply(check, part)
        fac.extend([part] if len(values) == k else split_squarefree(part))
    if check != f or len(fac) != k:
        raise ArithmeticError('invalid factor split')
    return fac


def absolute(f):
    """Return (lex leading coefficient, [(monic absolute prime, multiplicity)])."""
    if not f:
        raise ValueError('zero has no prime factorization')
    m = len(max(f))
    if any(len(e) != m or min(e) < 0 or not c for e, c in f.items()):
        raise ValueError('expected a sparse ordinary polynomial without explicit zeros')
    lc = f[max(f)]
    active = [j for j in range(m) if any(e[j] for e in f)]
    if not active:
        return lc, []
    reduced = {tuple(e[j] for j in active): c for e, c in f.items()}
    u = separating_direction(reduced)
    p = monic(shear(reduced, u))
    sq = annihilator(p, derivative(p, 0))
    parts = split_squarefree(sq)
    one = {(0,)*m: ONE}
    left, check = monic(f), scaled(one, lc)
    factors = []
    for h in parts:
        small = shear(h, tuple(-v for v in u))
        big = {}
        for e, a in small.items():
            v = [0]*m
            for j, x in zip(active, e, strict=True):
                v[j] = x
            big[tuple(v)] = a
        prime = monic(big)
        if max(prime) == (0,)*m:
            raise ArithmeticError('unexpected constant factor')
        times = 0
        while True:
            q, rem = divide(left, prime)
            if rem:
                break
            times += 1
            left = q
            check = multiply(check, prime)
        if not times:
            raise ArithmeticError('factor does not divide')
        factors.append((prime, times))
    if left != one or check != f:
        raise ArithmeticError('factorization did not reconstruct input')
    return lc, factors
