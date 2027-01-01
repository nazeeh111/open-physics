"""Small exact polynomial toolbox for the quota reference calculation.

Coefficients are stored from the constant term upward.  Sturm signs and
square-free reduction follow the integer conventions of the project's
tradeoffs/profiles/software/sturmcheck.py.  No import of the solvers.
"""

from fractions import Fraction as F
from itertools import pairwise
from math import gcd, isqrt, lcm


def trim(p):
    q = list(p)
    while q and not q[-1]:
        q.pop()
    return tuple(q)


def primitive(p):
    """Clear denominators and divide by a positive gcd, preserving sign."""
    q = trim(p)
    if not q:
        return ()
    den = lcm(*(v.denominator for v in q))
    nums = tuple(v.numerator * (den // v.denominator) for v in q)
    c = gcd(*nums)
    return tuple(v // c for v in nums)


def canonical(p):
    q = primitive(p)
    return tuple(-x for x in q) if q and q[-1] < 0 else q


def add(a, b):
    p, q = (a, b) if len(a) >= len(b) else (b, a)
    return trim([u + v for u, v in zip(p, q)] + list(p[len(q) :]))


def scale(p, n):
    return trim(x * n for x in p)


def mul(a, b):
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return tuple(out)


def deriv(p):
    return tuple(j * v for j, v in enumerate(p) if j)


def diffquot(terms):
    """Numerator of the logarithmic derivative of a weighted product.

    The powers may be negative. Constant factors can be removed first.
    Zeros and poles of the product itself are never needed at a strict
    maximum on an open piece.
    """
    weights = {}
    for poly, exponent in terms:
        factor = canonical(poly)
        if len(factor) > 1:
            weights[factor] = weights.get(factor, 0) + exponent
    a, b = (), (1,)
    for factor, w in weights.items():
        if w:
            a = add(mul(a, factor), scale(mul(b, deriv(factor)), w))
            b = mul(b, factor)
    return canonical(a)


def divide(p, q):
    """Primitive quotient and remainder, each up to a positive factor."""
    if not q:
        raise ZeroDivisionError
    num = list(p)
    out = [0] * max(0, len(p) - len(q) + 1)
    while len(num) >= len(q):
        i = len(num) - len(q)
        c = F(num[-1], q[-1])
        out[i] = c
        for j, coefficient in enumerate(q):
            num[i + j] -= c * coefficient
        while num and not num[-1]:
            num.pop()
    return primitive(out), primitive(num)


def remainder(p, q):
    """Positive multiple of the remainder, using integer pseudo-division."""
    if not q:
        raise ZeroDivisionError
    if len(q) == 1:
        return ()
    u = abs(q[-1])
    sign_q = 1 if q[-1] > 0 else -1
    while len(p) >= len(q):
        a = p[-1] * sign_q
        d = gcd(a, u)
        c = a // d
        k = len(p) - len(q)
        v = [z * (u // d) for z in p]
        for j, coefficient in enumerate(q):
            v[k + j] -= c * coefficient
        p = trim(v)
    return primitive(p)


def chain(p):
    """Sturm chain with only sign-preserving rescalings."""
    if not p:
        raise ValueError("zero polynomial has no finite isolation")
    seq = [p, primitive(deriv(p))]
    while seq[-1]:
        rem = remainder(*seq[-2:])
        seq.append(scale(rem, -1))
    return tuple(seq[:-1])


def remove_roots(p, excluded):
    """Delete all distinct roots shared with excluded from square-free p."""
    if not excluded or len(p) < 2:
        return p
    a, b = p, excluded
    while b:
        a, b = b, remainder(a, b)
    return p if len(a) == 1 else canonical(divide(p, a)[0])


def squarefree(p):
    p = canonical(p)
    if len(p) <= 1:
        return p
    common_factor = chain(p)[-1]
    if len(common_factor) == 1:
        return p
    a, rem = divide(p, common_factor)
    if rem:
        raise ArithmeticError("square-free division")
    return canonical(a)


def sign(p, x):
    num, den = x.numerator, x.denominator
    value, d = p[-1], 1
    for v in p[-2::-1]:
        d *= den
        value = value * num + v * d
    return (value > 0) - (value < 0)


def variations(seq, x):
    last = total = 0
    for f in seq:
        t = sign(f, x)
        if t:
            total += last * t < 0
            last = t
    return total


def isolate(p, bits):
    """Cover every real root strictly between -1 and 1 by dyadic boxes.

    p must be square-free. Rational endpoint roots are removed first.
    Each nontrivial box (l,h] has exactly one root, and an exact dyadic
    root may instead be recorded as a singleton.
    """
    p = remove_roots(p, (-1, 0, 1))
    if len(p) < 2:
        return ()
    if len(p) == 2:
        x = F(-p[0], p[1])
        return ((x, x),) if -1 < x < 1 else ()
    seq = chain(p)
    a, b = F(-1), F(1)
    stack = [(a, b, variations(seq, a), variations(seq, b))]
    out = []
    while stack:
        l, h, vl, vh = stack.pop()
        if vl == vh:
            continue
        if vl < vh:
            raise ArithmeticError("increasing Sturm variation")
        if vl == vh + 1:
            if sign(p, h) == 0:
                out.append((h, h))
                continue
            if (h - l) * (1 << bits) <= 1:
                out.append((l, h))
                continue
            # A square-free simple root is bracketed by a sign change.
            # Avoid this shortcut if the excluded left endpoint is a root.
            s = sign(p, l)
            if s:
                while (h - l) * (1 << bits) > 1:
                    mid = (l + h) / 2
                    t = sign(p, mid)
                    if not t:
                        l = h = mid
                        break
                    if t == s:
                        l = mid
                    else:
                        h = mid
                out.append((l, h))
                continue
        mid = (l + h) / 2
        vm = variations(seq, mid)
        stack.extend(((mid, h, vm, vh), (l, mid, vl, vm)))
    if len(out) != variations(seq, a) - variations(seq, b):
        raise ArithmeticError("missing isolated root")
    return tuple(out)


def rational(x):
    return x.numerator, 0, x.denominator


def quadratic_roots(p):
    """Distinct keys (a,signed_discriminant,c) for degree at most two."""
    p = canonical(p)
    if len(p) < 2:
        return set()
    if len(p) == 2:
        return {rational(F(-p[0], p[1]))}
    c, b, a = p
    delta = b * b - 4 * a * c
    if delta < 0:
        return set()
    s = isqrt(delta)
    if s * s == delta:
        return {rational(F(-b + j * s, 2 * a)) for j in (-1, 1)}
    # A nonsquare discriminant forces the primitive irreducible
    # quadratic to be the minimal polynomial, so the key is canonical.
    return {(-b, delta, 2 * a), (-b, -delta, 2 * a)}


def enclose(key, bits):
    a, d, c = key
    if d == 0:
        x = F(a, c)
        return x, x
    k = isqrt(abs(d) << (2 * bits))
    v = (a << bits) + (k if d > 0 else -k - 1)
    return F(v, c << bits), F(v + 1, c << bits)


def cuts(keys):
    """Rational samples between exactly ordered algebraic cuts in [-1,1]."""
    left, right = rational(-1), rational(1)
    keys = keys | {left, right}
    bits = 16
    while True:
        triples = sorted((*enclose(k, bits), k) for k in keys)
        if all(a[1] < b[0] for a, b in pairwise(triples)):
            break
        bits *= 2
    for (_, a, k), (b, _, l) in pairwise(triples):
        if a >= -1 and b <= 1:
            yield k, (a + b) / 2, l
