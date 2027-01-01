"""Sharp separability test for one projective measurement on a qubit.

All rational calculations. A complex matrix acts on stacked real and
imaginary coordinates. The unknown block is free subject to the stated
operator floor. See docs/revival.md for the exact completion theorem.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json

from .spectra import _MISSING, _keys, number, same_json


def _add(a, b, x=1, y=1):
    return [[x*r+y*s for r, s in zip(p, q)] for p, q in zip(a, b)]


def _real(re, im):
    return [r+[-v for v in t] for r, t in zip(re, im)]+[t+r for t, r in zip(im, re)]


def _matrix(data, d):
    if (type(data) is not list or len(data) != d or
            any(type(row) is not list or len(row) != d for row in data)):
        raise ValueError("expected equal square blocks")
    re = [[Q(0)]*d for _ in data]
    im = [[Q(0)]*d for _ in data]
    for i, row in enumerate(data):
        for j, entry in enumerate(row):
            if type(entry) is list:
                if len(entry) != 2:
                    raise ValueError("a complex entry is [real, imaginary]")
                re[i][j], im[i][j] = map(number, entry)
            else:
                re[i][j] = number(entry)
    a = _real(re, im)
    if any(a[i][j] != a[j][i] for i in range(2*d) for j in range(i)):
        raise ValueError("expected Hermitian blocks")
    return a


def _product(a, b):
    """Real representation of the complex tensor product."""
    d = len(a)//2
    pairs = [(i, k) for i in range(d) for k in range(d)]
    re = [[a[i][j]*b[k][l]-a[d+i][j]*b[d+k][l] for j, l in pairs] for i, k in pairs]
    im = [[a[i][j]*b[d+k][l]+a[d+i][j]*b[k][l] for j, l in pairs] for i, k in pairs]
    return _real(re, im)


def _negative(a):
    """Return a rational vector of negative quadratic form, or None if PSD."""
    steps = []
    while a:
        piv, *row = a[0]
        vec = [Q(0)]*len(a)
        if piv < 0:
            vec[0] = Q(1)
            break
        if not piv:
            j = next((j for j, x in enumerate(a[0]) if x), None)
            if j is not None:
                vec[j] = Q(1)
                vec[0] = -(abs(a[j][j])+1)/(2*a[0][j])
                break
            steps.append(row)
            a = [r[1:] for r in a[1:]]
        else:
            fac = [r/piv for r in row]
            steps.append(fac)
            a = [[t-r[0]*f for t, f in zip(r[1:], fac)] for r in a[1:]]
    else:
        return None
    for fac in reversed(steps):
        vec.insert(0, -sum(x*y for x, y in zip(fac, vec)))
    return vec


def _quad(a, v):
    return sum(x*sum(r*y for r, y in zip(row, v)) for x, row in zip(v, a))


def _vector(v):
    d = len(v)//2
    return [[str(x), str(y)] for x, y in zip(v[:d], v[d:])]


def completion(p, q, h, l):
    """Input blocks realified as above. Require rho >= I tensor h.

    Test all completions after adding I tensor l. The interval in z opens
    to the right for the first inequality and to the left for the second.
    Its two endpoints can coincide at an irrational number.
    """
    a, b = _add(p, h, 1, -1), _add(q, h, 1, -1)
    c, d = _add(q, l), _add(p, l)
    if any(_negative(t) is not None for t in (a, b, h, l)):
        raise ValueError("inconsistent floor, blocks or addition")
    low, high = Q(-1), Q(1)
    step = 0
    while True:
        z = (low+high)/2
        u = _negative(_add(c, a, 1+z, z-1))
        v = _negative(_add(d, b, 1-z, -1-z))
        if u is None and v is None:
            return dict(status="all separable", method="rescaling", z=str(z))
        if u is not None and v is not None:
            # X = a u v* b / sqrt(num).  The partial transpose, with the
            # two qubit labels swapped, has a negative two-vector minor.
            num = _quad(a, u)*_quad(b, v)
            den = _quad(c, u)*_quad(d, v)
            if not num > den >= 0:
                raise ArithmeticError("invalid coherence witness")
            return dict(status="entangled completion exists", method="rank one",
                        u=_vector(u), v=_vector(v), normalizer_squared=str(num),
                        shifted_minor_determinant=str(den-num))
        if u is not None:
            low = z
        else:
            high = z
        step += 1
        if step == 16:
            # Exact boundary decision. Failure implies a strictly open
            # interval of z where both quadratic forms are negative.
            tensor = _add(_product(c, d), _product(a, b), 1, -1)
            if _negative(tensor) is None:
                return dict(status="all separable", method="positive tensor difference")


def _squared(v):
    return sum(t*t for t in v)


def axis_test(a, b, c, m, n):
    """All completions have negativity at most n. Inputs already validated."""
    r = 1-2*m+2*n
    return _squared(x*r-b*y for x, y in zip(c, a)) <= (2*r*(m+n))**2


def axis_data(a, b, c, m):
    if not 0 <= m <= Q(1, 4):
        raise ValueError("eigenvalue floor outside [0,1/4]")
    for sign in (1, -1):
        w = 1+sign*b-4*m
        if w < 0 or _squared(x+sign*y for x, y in zip(a, c)) > w*w:
            raise ValueError("conditional spin block violates the eigenvalue floor")


def max_negativity(a, b, c, m):
    """Enclose the attained maximum on the original pair, width <= 10^-12."""
    axis_data(a, b, c, m)
    if axis_test(a, b, c, m, Q(0)):
        return Q(0), Q(0)
    scale = 10**12
    lo, hi = 0, scale//2
    while hi-lo > 1:
        k = (lo+hi)//2
        if axis_test(a, b, c, m, Q(k, scale)):
            hi = k
        else:
            lo = k
    return Q(lo, scale), Q(hi, scale)


def _bloch(t, v):
    x, y, z = v
    return _real([[(t+z)/4, x/4], [x/4, (t-z)/4]],
                 [[Q(0), -y/4], [y/4, Q(0)]])


def _axis(data):
    _keys(data, ("schema", "kind", "source", "assumptions", "remote", "measured",
                 "correlations", "eigenvalue_floor", "negativity_cap"))
    if any(type(data[k]) is not list or len(data[k]) != 3 for k in ("remote", "correlations")):
        raise ValueError("expected two triples in identical Pauli order")
    a, c = (tuple(map(number, data[k])) for k in ("remote", "correlations"))
    b, m, n = (number(data[k]) for k in ("measured", "eigenvalue_floor", "negativity_cap"))
    if not 0 <= n <= Q(1, 2):
        raise ValueError("negativity cap outside [0,1/2]")
    worst = max_negativity(a, b, c, m)
    p, q = [_bloch(1+j*b, [x+j*y for x, y in zip(a, c)]) for j in (1, -1)]
    zero = (Q(0),)*3
    out = completion(p, q, _bloch(4*m, zero), _bloch(4*n, zero))
    holds = axis_test(a, b, c, m, n)
    if holds != (out["status"] == "all separable"):
        raise ArithmeticError("scalar and matrix tests disagree")
    return dict(all_original_pairs_separable=(worst[1] == 0),
                maximum_negativity=list(map(str, worst)), requested_cap=str(n),
                cap_holds=holds, after_adding_cap_times_identity=out)


def _blocks(data):
    _keys(data, ("schema", "kind", "source", "assumptions", "plus", "minus",
                 "floor_block", "added_block"))
    if type(data["plus"]) is not list or not data["plus"]:
        raise ValueError("need nonempty square blocks")
    d = len(data["plus"])
    p, q, h, l = [_matrix(data[k], d) for k in ("plus", "minus", "floor_block", "added_block")]
    if sum(p[i][i]+q[i][i] for i in range(d)) != 1:
        raise ValueError("outcome blocks must have total trace one")
    return dict(region_dimension=d, added_trace=str(2*sum(l[i][i] for i in range(d))),
                after_addition=completion(p, q, h, l))


def report(data, supplied=_MISSING):
    method = {"qr-axis/1": _axis, "qr-blocks/1": _blocks}.get(data.get("schema"))
    if (not method or data.get("kind") not in ("measurement", "summary", "design", "fit", "simulation")
            or not all(type(data.get(k)) is str and data[k].strip() for k in ("source", "assumptions"))):
        raise ValueError("state the evidence and scope of the spin blocks")
    out = method(data)
    out.update(kind=data["kind"], source=data["source"], assumptions=data["assumptions"],
               input_sha256=sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out, supplied):
        raise ValueError("conditional blocks report mismatch")
    return out
