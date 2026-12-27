"""Exact polynomials. Lists run from constant term to highest power."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, gcd, isqrt, lcm
from heapq import heappop, heappush
import json
import os
from pathlib import Path
from tempfile import NamedTemporaryFile


def require(test, msg):
    if not test:
        raise ValueError(msg)


def number(x):
    require(type(x) in (int, str, Q), "use integers or quoted rational numbers")
    return Q(x)


def natural(n, minimum=0):
    require(type(n) is int and n >= minimum, "invalid natural number")
    return n


def _pairs(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON field")
    return obj


def _bad(x):
    raise ValueError(f"JSON number {x!r} must be a quoted rational")


def read(path):
    return json.loads(Path(path).read_text(), parse_float=_bad,
                      parse_constant=_bad, object_pairs_hook=_pairs)


def save(path, obj):
    """Leave no partially written result at the resume path."""
    path = Path(path)
    payload = json.dumps(obj, default=str, separators=(",", ":"), sort_keys=True) + "\n"
    with NamedTemporaryFile("w", dir=path.parent, delete=False) as out:
        out.write(payload)
        out.flush()
        os.fsync(out.fileno())
    os.replace(out.name, path)


def trim(a):
    p = list(a)
    while p and not p[-1]:
        p.pop()
    return p or [0]


def add(p, q):
    c = [0]*max(len(p), len(q))
    for a in (p, q):
        for j, x in enumerate(a):
            c[j] += x
    return trim(c)


def scale(p, c):
    return trim(x*c for x in p)


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    if any(isinstance(x, Q) for x in p) or any(isinstance(x, Q) for x in q):
        a, d = common(p)
        b, e = common(q)
        return [Q(x, d*e) for x in mul(a, b)]
    a = [0]*(len(p)+len(q)-1)
    for i, u in enumerate(p):
        if u:
            for j, v in enumerate(q):
                if v:
                    a[i+j] += u*v
    return trim(a)


def product(polys):
    p = [1]
    for q in polys:
        p = mul(p, q)
    return p


def power(a, n):
    natural(n)
    p = [1]
    while n:
        if n & 1:
            p = mul(p, a)
        n >>= 1
        if n:
            a = mul(a, a)
    return p


def evaluate(a, x):
    y = 0
    for u in reversed(a):
        y = y*x+u
    return y


@lru_cache(maxsize=None)
def T(n):
    """Power coefficients of T_n."""
    natural(n)
    if n < 2:
        return (0,)*n + (1,)
    return tuple(sub([0]+scale(T(n-1), 2), T(n-2)))


def from_cheb(c):
    a = [0]
    for i, x in enumerate(c):
        if x:
            a = add(a, scale(T(i), x))
    return a


def to_cheb(a):
    # A common power of two absorbs all leading-coefficient divisions.
    n = len(a)
    nums, den = common(a)
    r = [x << n for x in nums]
    c = [0]*n
    for i in reversed(range(n)):
        if r[i]:
            t = T(i)
            v, rem = divmod(r[i], t[-1])
            require(not rem, "integer back-substitution")
            c[i] = Q(v, den << n)
            for j in range(i):
                if t[j]:
                    r[j] -= v*t[j]
    return trim(c)


def parse(obj):
    k = natural(obj["k"], 1)
    q = natural(obj["q"], 1)
    c = obj["coefficients"]
    require(isinstance(c, list) and c and len(c) <= 2*k*q+1, "coefficient count")
    a = trim(map(number, c))
    basis = obj.get("basis", "power")
    require(basis in ("power", "chebyshev"), "unknown basis")
    a = from_cheb(a) if basis == "chebyshev" else a
    require(a != [0], "zero target")
    return k, q, a


def common(p):
    d = lcm(*(x.denominator for x in p))
    a = [x.numerator*(d//x.denominator) for x in p]
    return a, d


def primitive(p):
    a, _ = common(trim(p))
    g = gcd(*a) or 1
    if a[-1] < 0:
        g = -g
    return [x//g for x in a]


def ceil(q):
    return -(-q.numerator//q.denominator)


def upward(x, bits):
    """Round away from zero for a nonnegative argument."""
    u = 1 << bits
    return Q(ceil(x*u), u)


def sqrt_bounds(x, bits=45):
    require(x >= 0, "negative square root")
    b = 1 << bits
    z = isqrt(x.numerator*b*b//x.denominator)
    lo = Q(z, b)
    return lo, (lo if lo*lo == x else Q(z+1, b))


def bernstein(p):
    """Integer controls for p(2t−1) with one common positive denominator."""
    a, d = common(trim(p))
    n = len(a)-1
    weights = [comb(n, j) for j in range(n+1)]
    s = lcm(*weights)
    # Forward Taylor coefficients in t divided by binomial(n,j).
    t = [((s//weights[j]) << j) *
         sum((-1)**(i-j)*comb(i, j)*a[i] for i in range(j, n+1))
         for j in range(n+1)]
    return [sum(comb(i, j)*t[j] for j in range(i+1)) for i in range(n+1)], d*s


def subdivide(c):
    m = len(c)
    l, r = [0]*m, [0]*m
    for i in range(m):
        l[i], r[-1-i] = c[0] << (m-i-1), c[-1] << (m-i-1)
        c = [x+y for x, y in zip(c, c[1:])]
    return l, r


def norm(p, bits=30, max_nodes=40000):
    """Return [lower, upper, location, prefix tree] for the absolute norm.

    '1' splits a node into two equal halves, '0' accepts the convex hull.
    The bounds are exact fractions, including the value at the witness.
    """
    p = trim(p)
    c, den = bernstein(p)
    n = len(p)-1
    heap = []
    cuts = set()
    best, where = Q(-1), Q(-1)

    def push(b, depth, idx):
        nonlocal best, where
        divisor = den << (n*depth)
        for j, end in ((0, b[0]), (1, b[-1])):
            y = Q(abs(end), divisor)
            if y > best:
                best = y
                where = Q(2*(idx+j), 1 << depth)-1
        heappush(heap, (-Q(max(map(abs, b)), divisor), depth, idx, b))

    def encode(depth, idx):
        if (depth, idx) not in cuts:
            return "0"
        return "1"+encode(depth+1, 2*idx)+encode(depth+1, 2*idx+1)

    push(c, 0, 0)
    while -heap[0][0] > best*(1+Q(1, 1 << bits)):
        require(len(cuts) < max_nodes, "subdivision budget, reduce --bits or increase budget")
        _, depth, idx, b = heappop(heap)
        cuts.add((depth, idx))
        for i, child in enumerate(subdivide(b)):
            push(child, depth+1, 2*idx+i)
    return [best, -heap[0][0], where, encode(0, 0)]


def resource(amplitude, precision=Q(1, 100), failure=Q(1, 20)):
    """A sufficient integer Hoeffding count with an upper bound on log.

    Round 2/failure up to a power of two, and use log 2 < 0.694.
    """
    require(precision > 0 and 0 < failure < 1 and amplitude >= 0, "budget parameters")
    m = (ceil(2/Q(failure))-1).bit_length()
    return ceil(2*Q(amplitude)**2*m*Q(347, 500)/precision**2)

