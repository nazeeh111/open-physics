"""Exact arithmetic and input validation for the amplitude comparison."""

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import sys

# Use the same positive cubic root as the readout certificate.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from readouts import Field, S, ZERO, ONE, bracket, t, w as GAMMA


def need(condition, message):
    if not condition:
        raise ValueError(message)


def distinct_keys(items):
    out = {}
    for k, v in items:
        need(k not in out, "repeated JSON key " + k)
        out[k] = v
    return out


def read(path):
    text = sys.stdin.read() if path == "-" else Path(path).read_text(encoding="utf-8")
    return json.loads(text, object_pairs_hook=distinct_keys)


def digest(data):
    return sha256(json.dumps(data, sort_keys=True, separators=(",", ":"),
                            allow_nan=False).encode()).hexdigest()


def entry(x):
    if type(x) is int:
        return Field(x)
    if isinstance(x, str):
        if x == "t":
            return t
        q = Fraction(x)
        return Field(q.numerator, 0, 0, q.denominator)
    if isinstance(x, dict) and set(x) == {"cubic"}:
        v = x["cubic"]
        need(isinstance(v, list) and len(v) == 4 and
             all(type(y) is int for y in v) and v[3] > 0,
             "cubic entry needs four integers with a positive denominator")
        return Field(*v)
    raise ValueError("use integers, quoted rationals, the symbol t, or cubic entries")


@lru_cache(maxsize=16)
def roots(bits):
    den = 1 << bits
    return (*bracket(den), den)


def bounds(value, bits):
    """Bounds with a common positive denominator. They enclose both signs."""
    lo, hi, d = roots(bits)
    a, b, c = value.a, value.b, value.c
    return (a*d*d + min(b*lo, b*hi)*d + min(c*lo*lo, c*hi*hi),
            a*d*d + max(b*lo, b*hi)*d + max(c*lo*lo, c*hi*hi),
            value.d*d*d)


def sign(x):
    if x == 0:
        return 0
    bits = 64
    while True:
        a, b, _ = bounds(x, bits)
        if a > 0 or b < 0:
            return 1 if a > 0 else -1
        # A nonzero polynomial of degree at most two cannot vanish at s.
        bits *= 2


def floor_grid(x, digits):
    scale = 10**digits
    bits = 96
    while True:
        a, b, d = bounds(x, bits)
        n = a*scale//d
        if n == b*scale//d:
            return n
        bits *= 2


def number(x, up=False, digits=10):
    n = -floor_grid(-x, digits) if up else floor_grid(x, digits)
    z = str(abs(n)).zfill(digits+1)
    return ("-" if n < 0 else "") + z[:-digits] + "." + z[-digits:]


def show(x):
    lo, hi = number(x), number(x, True)
    return lo if lo == hi else "[" + lo + ", " + hi + "]"


def matrix(obj, rows, cols):
    need(isinstance(obj, list) and len(obj) == rows and
         all(isinstance(row, list) and len(row) == cols for row in obj),
         f"expected a {rows} by {cols} matrix")
    return [[entry(x) for x in row] for row in obj]


def eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a, strict=True)]


def add(a, b):
    return [[x+y for x, y in zip(u, v, strict=True)] for u, v in zip(a, b, strict=True)]


def scaled(c, a):
    return [[x*c for x in r] for r in a]


def sub(a, b):
    return add(a, scaled(-1, b))


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True) if x != 0 and y != 0), ZERO)


def prod(a, b):
    bt = transpose(b)
    return [[dot(r, c) for c in bt] for r in a]


def gram(a):
    return prod(transpose(a), a)


def ip(a, b):
    return sum((dot(x, y) for x, y in zip(a, b, strict=True)), ZERO)


def norm2(a):
    return ip(a, a)


def trace(a):
    return sum((r[i] for i, r in enumerate(a)), ZERO)


def total(mats):
    it = iter(mats)
    res = next(it)
    for a in it:
        res = add(res, a)
    return res


def psd(a, name):
    """Exact symmetric elimination. A zero pivot requires its whole row to vanish."""
    need(a == transpose(a), name + " is asymmetric")
    n = len(a)
    b = [r.copy() for r in a]
    for i in range(n):
        d = sign(b[i][i])
        need(d >= 0, f"{name} has a negative pivot at {i}")
        if not d:
            need(all(b[i][j] == 0 for j in range(i+1, n)),
                 f"{name} has a nonzero entry at a null pivot {i}")
            continue
        inv = b[i][i].inverse()
        for j in range(i+1, n):
            m = b[i][j]*inv
            if m != 0:
                for k in range(j, n):
                    b[j][k] -= m*b[i][k]


def support(a):
    """Orthogonal projection onto the row space, with no square roots."""
    p = scaled(0, eye(len(a)))
    for row in a:
        projected = [dot(r, row) for r in p]
        v = [x-y for x, y in zip(row, projected, strict=True)]
        d = dot(v, v)
        if d != 0:
            p = add(p, scaled(d.inverse(), [[x*y for y in v] for x in v]))
    return p
