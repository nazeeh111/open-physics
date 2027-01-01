"""Spatial entanglement of a reduced spin interval from two static means.

There is no Gaussian assumption on the unknown state. The reference
Fourier series only selects quadratic tests. The proof of the bounds,
including the individual cut events, is in paper/interval.tex.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import isqrt, ceil, comb, lcm
from typing import NamedTuple
import json

from .geometry import up, down
from .spectra import _keys, number, same_json, _MISSING

Z = Q(0)
ONE = Q(1)
DEC = 10**32
ROOT = 10**24
COEF = 10**58


def _ceil(q, s=DEC):
    return Q(ceil(q*s), s)


def _floor(q, s=DEC):
    return -_ceil(-q, s)


def _root(q):
    """Square root rounded upward, including exact zero."""
    a = ceil(q*ROOT*ROOT)
    if a < 0:
        raise ArithmeticError("negative squared norm")
    return Q(1+isqrt(a-1), ROOT) if a else Z


def _dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True) if a and b), Z)


def _action(rows, x):
    # Frame matrices use a common denominator. Clear denominators of
    # the vector once, outside the quadratic loop.
    den = lcm(*(v.denominator for v in x))
    vec = [v.numerator*(den//v.denominator) for v in x]
    return tuple(Q(sum(a*b for a, b in zip(row, vec, strict=True)), den*10**30)
                 for row in rows)


def _l1(x):
    return sum(map(abs, x), Z)


def _l2(x):
    return _root(_dot(x, x))


def _combine(x, a, y):
    return tuple(i-a*j for i, j in zip(x, y, strict=True))


def _scale(x, a):
    return tuple(i*a for i in x)


def _unit(x):
    r = _l2(x)
    return tuple(_floor(v/r, 10**12) for v in x) if r else x


def _k(k):
    return Q(comb(2*k, k), 4**k)


@lru_cache(maxsize=64)
def coefficients(lam, length):
    """Midpoints with an error <= 10^-44 per coefficient.

    Expand the square root and its reciprocal. Floor each positive
    coefficient of the two factors in units of 1/COEF, take their exact
    integer convolution and bound the omitted tail independently.
    """
    if not 0 < lam <= Q("0.9") or length < 2:
        raise ValueError("use a positive reference ratio at most 0.9 and length >= 2")
    kmax = 16
    while lam**(2*kmax)/(1-lam**2) > Q(1, 10**48):
        kmax += 16
    if Q(3*kmax+2, COEF) > Q(1, 10**48):
        raise ArithmeticError("precision allowance exhausted")
    a, b = [COEF], [COEF]
    # t(z)=(1-lambda z)^1/2 (1-lambda/z)^(-1/2).
    u = ONE
    for j in range(1, length+kmax):
        u *= lam*Q(2*j-1, 2*j)
        b.append(int(u*COEF))
        a.append(-int(u*COEF/(2*j-1)))
    return {j: Q(sum(a[k+max(0, j)]*b[k+max(0, -j)]
                     for k in range(kmax)), COEF**2)
            for j in range(1-length, length)}


def support(lam):
    t = coefficients(lam, 2)
    mu = t[0]-lam*t[1]
    return _floor(mu-Q(2, 10**44), 10**42), _ceil(mu+Q(2, 10**44), 10**42)


def _directions(rows, count=2):
    """Short power iteration for candidate test vectors. No eigenvalue claim."""
    n = len(rows)
    half = n//2
    zero = (Z,)*n
    left, right = [], []
    tr = tuple(zip(*rows))
    for k in range(count):
        x = tuple(Q(int(j == k)) for j in range(n))
        for _ in range(5):
            y = _action(tr, x)
            u = _combine(x, ONE, _action(rows, y))
            u = u[:half]+zero[half:]
            for old in left:
                u = _combine(u, _dot(old, u), old)
            x = _unit(u)
        left.append(x)
        right.append(_unit(_action(tr, x)))
    return tuple(left), tuple(right)


class Error(NamedTuple):
    base: Q
    worst: Q

    def at(self, r):
        return self.base+self.worst*r


class Probe(NamedTuple):
    ratio: Q
    rank: int
    excess: Error
    sigma: Error
    penalty: Error

    def price(self, r):
        """Upper bound p from p mu <= sqrt[p(1-p)] sigma + (1-p) h."""
        m = self.excess.at(r)
        if m <= 0:
            return ONE
        s, h = self.sigma.at(r), self.penalty.at(r)
        t = s+_root(s*s+4*m*h)
        return _ceil(t*t/(t*t+4*m*m), 10**18)


class Frame:
    """Proof data on one boundary frame, reusable at different scores."""

    def __init__(self, low, high, size):
        if not 0 < low <= high <= Q(".9") or not 4 <= size <= 128:
            raise ValueError("check the interval and boundary frame")
        self.low, self.high = low, high
        lam = (low+high)/2
        # The symbol derivative is bounded by 1/(1-high^2).
        self.drift = _ceil((high-low)/(2*(1-high*high)))
        self.grid = Q(size, 10**30)
        co = coefficients(lam, size)
        self.rows = tuple(tuple(_floor(co[i-j], 10**30) for j in range(size)) for i in range(size))
        self.n = size
        self.packed = tuple(tuple(int(v*10**30) for v in row) for row in self.rows)
        self.flip = tuple(zip(*self.packed))
        self.modes = _directions(self.packed)
        self.cache = {}
        self.tests = {}

    def _leak(self, x, side):
        """Upper bound on ||(1-P) T^* x|| for any lambda in the box."""
        key = (x, side)
        if key not in self.cache:
            proj = _action(self.packed if side else self.flip, x)
            # Each entry of the nominal matrix is floored to 10^-30.
            # Add the coefficient enclosure before taking the square root.
            leak2 = _dot(x, x)*(1+4*self.grid)-_dot(proj, proj)
            self.cache[key] = _root(leak2)+self.drift*_l2(x)
        return self.cache[key]

    def _loss(self, x, y, w):
        if not w:
            return Error(Z, Z)
        xy = _dot(x, _action(self.packed, y))
        norm = _l2(x)*_l2(y)
        budget = abs(w)*norm*(1+self.drift+2*self.grid)-w*xy
        change = abs(w)*min(_l1(x)*_l2(y), _l1(y)*_l2(x))
        return Error(_ceil(budget), _ceil(change))

    def _term(self, x, y, side):
        """Bound the standard deviation of x^T C y from the specified side."""
        if side:
            x, y = y, x
        z = _l2(y)
        return Error(_ceil(self._leak(x, side)*z), _ceil(_l1(x)*z))

    def _excess(self, a):
        g = self.rows
        k = _root(1+a*a)+_root(1+1/(a*a))
        mu = (g[0][0]-1)*(a+1/a)+g[0][1]-g[1][0]
        return Error(_floor(mu-k*(self.drift+2*self.grid)), -k)

    def _probe(self, i, a, rank):
        """Use an exact identity for the 2 by 2 edge witness in the frame."""
        e = tuple(Q(int(j == i)) for j in range(self.n))
        f = (Z,)+e[:-1]
        u, v = _combine(f, -a, e), _combine(_scale(f, 1/a), ONE, e)
        x, y = [p[:rank] for p in self.modes]
        std, caps = [], []
        # (I-XX^T) W
        for j, row in ((i, u), (i+1, v)):
            r = e if j == i else f
            for p in x:
                r = _combine(r, p[j], p)
            std.append(self._term(r, row, False))
        # X X^T W (I-YY^T) and X (X^T W Y) Y^T.
        # X and Y need not be orthogonal or normalized.
        for j, p in enumerate(x):
            b = _combine(_scale(u, p[i]), -p[i+1], v)
            z = b
            for k, q in enumerate(y):
                w = _dot(q, b)
                z = _combine(z, w, q)
                if j == k:
                    caps.append(self._loss(p, q, w))
                else:
                    term = self._term(p, q, j < k)
                    std.append(Error(_ceil(abs(w)*term.base), _ceil(abs(w)*term.worst)))
            std.append(self._term(p, z, True))

        def total(terms):
            return Error(sum((a.base for a in terms), Z), sum((a.worst for a in terms), Z))
        return Probe(a, rank, self._excess(a), total(std), total(caps))

    def edge(self, i):
        if i not in self.tests:
            if i < 0 or i+1 >= self.n:
                raise ValueError("edge outside the frame")
            # The selection changes tightness only. Every test bounds the
            # same event in every physical state obeying the input.
            ratios = (Q(13, 20), Q(3, 4), Q(17, 20), Q(1)) if i < 3 else (Q(17, 20), Q(1))
            self.tests[i] = tuple(self._probe(i, a, rank)
                                  for a in ratios for rank in (0, 1, 2))
        return self.tests[i]


@lru_cache(maxsize=16)
def _frame(low, high, width):
    return Frame(low, high, width)


def _edge_choice(frame, i, r):
    price, test = min(((test.price(r), test) for test in frame.edge(i)), key=lambda v: v[0])
    return dict(offset=i, a=str(test.ratio), directions=test.rank, upper=up(price, 18))


def _interior(frame, d, h):
    """Terms independent of n, and cost for one additional interior edge."""
    r, l = _root(d), frame.high
    mu = frame._excess(ONE).at(r)
    if mu <= 0:
        return ONE, ONE
    # |t_{+-j}| <= b_j lambda^j for j >= h+1. See paper/interval.tex.
    if (2*h+1)**2*(1-l*l) < 1:
        raise ArithmeticError("invalid tail envelope")
    tail = _k(h+1)*l**(h+1)*_root(2/(1-l*l))
    fixed = 8*(2*tail**2/(1-l*l)+4*r*tail/(1-l))/mu**2
    slope = 8*d/mu**2
    return _ceil(fixed, 10**20), _ceil(slope, 10**24)


def budget(low, high, defect, width, h):
    """One proof covers all n >= width, no matrix grows with n."""
    if (type(width) is not int or type(h) is not int or h < 1 or 2*h >= width
            or width < 4 or width > 128 or not 0 <= defect):
        raise ValueError("require 4 <= width <= 128, 1 <= h < width/2 and nonnegative defect")
    frame = _frame(low, high, width)
    r = _root(defect)
    rows = [_edge_choice(frame, i, r) for i in range(h)]
    cost = 2*sum(Q(row["upper"]) for row in rows)
    fixed, slope = _interior(frame, defect, h)
    cap = None
    if cost+fixed >= 1:
        cap = 0
    elif slope:
        cap = ceil((1-cost-fixed)/slope)+2*h
        if cap < width:
            cap = 0
    return dict(frame_sites=width, edge_count_each_end=h, edge_bounds=rows,
                boundary_sum_upper=up(cost, 18), tail_upper=up(fixed, 20),
                cost_per_interior_edge_upper=up(slope, 24), certified_through=cap)


def weight(plan, n):
    if type(n) is not int or n < plan["frame_sites"]:
        raise ValueError("the interval must contain the boundary frame")
    count = n-1-2*plan["edge_count_each_end"]
    cost = (Q(plan["boundary_sum_upper"])+Q(plan["tail_upper"])+
            max(0, count)*Q(plan["cost_per_interior_edge_upper"]))
    return max(Z, 1-cost)


def _physical(m, x, lam):
    """Construct a compatible state, or give a supporting-line contradiction.

    Tests the two lower bounds, not the entire data acquisition. A finite
    piece of the indicated infinite state works for a finite open chain.
    """
    if m <= 0 or x <= 1-m*m:
        return dict(status="product", block=1)
    left, right = Z, Q(".9")
    for j in range(46):
        a = right if j == 0 else lam if j == 1 else (left+right)/2
        _, upper = support(a)
        if m+a*x > upper:
            return dict(status="incompatible", ratio=str(a), score_upper=up(upper, 42))
        v = coefficients(a, 2)
        # A random translation of independent reduced ground-state
        # blocks keeps all one-site means and all but one bond per block.
        m0, x0 = v[0]-Q(1, 10**42), -v[1]-Q(1, 10**42)
        if m0 >= m and x0 > x:
            return dict(status="block product", ratio=str(a), block=ceil(x0/(x0-x)))
        if j == 0:
            continue
        if m0 < m:
            right = a
        else:
            left = a
    return dict(status="feasibility unresolved")


def _base(data):
    if (data["kind"] not in ("measurement", "summary", "design", "fit", "simulation")
            or data["ensemble"] not in ("stationary", "uniform-origins", "finite-open")
            or not all(type(data[k]) is str and data[k].strip() for k in
                       ("source", "assumptions", "axis_convention"))):
        raise ValueError("state the sampling, axes and provenance of the score")
    n, total = data["interval_sites"], data["chain_sites"]
    if type(n) is not int or n < 4:
        raise ValueError("specify an integer interval of at least four spins")
    if data["ensemble"] == "finite-open":
        if type(total) is not int or total < n:
            raise ValueError("the open chain must contain the requested interval")
    elif total is not None:
        raise ValueError("use null chain_sites for a bulk average")
    lam = number(data["test_ratio"])
    if not 0 < lam <= Q(".9"):
        raise ValueError("test ratio outside (0,0.9]")
    return n, total, lam


def report(data, supplied=_MISSING):
    """Two static Pauli means. A compatible product sets an explicit limit."""
    _keys(data, ("schema", "kind", "source", "assumptions", "axis_convention",
                 "test_ratio", "ensemble", "interval_sites", "chain_sites",
                 "polarization_lower", "xx_lower"))
    if data["schema"] != "qr-interval/1":
        raise ValueError("unknown interval schema")
    n, total, lam = _base(data)
    m, x = number(data["polarization_lower"]), number(data["xx_lower"])
    if min(m, x) < -1 or max(m, x) > 1:
        raise ValueError("Pauli lower bounds must lie in [-1,1]")
    comp = _physical(m, x, lam)
    score = m+lam*x*(Q(total-1, total) if total else ONE)
    lo, hi = support(lam)
    out = dict(kind=data["kind"], source=data["source"], ensemble=data["ensemble"],
               interval_sites=n, compatibility=comp, score_lower=str(score),
               support=[down(lo, 42), up(hi, 42)])
    # A finite chain can exceed an infinite-chain supporting line
    # before the missing seam is included. Only the extended inputs
    # can be contradicted by such a line.
    if total and comp["status"] == "incompatible":
        extension = _physical(m, x*Q(total-1, total), lam)
        comp = extension if extension["status"] == "incompatible" else dict(status="feasibility unresolved")
        out["compatibility"] = comp
    if score > hi or comp["status"] == "incompatible":
        out["status"] = "incompatible"
    elif comp["status"] == "feasibility unresolved":
        out["status"] = "feasibility unresolved"
    else:
        defect = 2*(hi-score)/(1-lam)
        frame, edge = (32, 12) if lam < Q(".72") else (48, 23)
        width = min(n, frame)
        plan = budget(lam, lam, defect, width, min((width-1)//2, edge))
        w = weight(plan, n)
        if total:
            w *= Q(total, total-n+1)
        if w > 1 or (w and n > comp["block"]):
            raise ArithmeticError("a lower bound contradicts the compatible preparation")
        target = ("specified interval" if data["ensemble"] == "stationary"
                  else "mean over all interval origins")
        out.update(status="genuinely entangled" if w else "open", target=target,
                   score_deficit_upper=up(hi-score, 36), genuine_weight_lower=down(w, 14),
                   proof=plan)
    out["input_sha256"] = sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    if supplied is not _MISSING and not same_json(out, supplied):
        raise ValueError("two-mean interval report mismatch")
    return out


def example():
    return dict(schema="qr-interval/1", kind="design", ensemble="stationary",
                source="Simultaneous lower limits proposed in docs/interval.md",
                axis_convention="Pauli Z along polarization, Pauli X along the easy axis of the chain",
                assumptions="Uniform spin halves on a stationary infinite chain. "
                            "True polarization and nearest-neighbor product respect both calibrated floors.",
                chain_sites=None, interval_sites=100, test_ratio=".655",
                polarization_lower=".88207", xx_lower=".34875")
