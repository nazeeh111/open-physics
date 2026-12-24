"""Exact input, fast root proposals, complete subdivision and rigorous disk tests.

All coefficient arrays are in ascending powers. No external packages.
"""
from fractions import Fraction as Q
from math import cos, gcd, isqrt, lcm, log, pi, sin


def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p or [0]


def add(a, b):
    out = [0] * max(len(a), len(b))
    for p in (a, b):
        for j, x in enumerate(p):
            out[j] += x
    return trim(out)


def scale(a, s):
    return trim([x*s for x in a])


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return trim(c)


def power(a, n):
    if n < 0:
        raise ValueError("negative degree")
    b = [1]
    while n:
        if n & 1:
            b = mul(b, a)
        n >>= 1
        if n:
            a = mul(a, a)
    return b


def evaluate(a, x):
    s = 0
    for t in reversed(a):
        s = s*x + t
    return s


def primitive(a):
    """Primitive integer coefficients with positive leading term."""
    a = trim(a)
    d = lcm(*(Q(t).denominator for t in a))
    v = [int(t*d) for t in a]
    g = gcd(*v) or 1
    if v[-1] < 0:
        g = -g
    return [x//g for x in v]


def divmod_poly(a, b):
    if not b[-1]:
        raise ValueError("zero divisor")
    v = list(a)
    q = [0]*max(1, len(a)-len(b)+1)
    while len(v) >= len(b) and v[-1]:
        j = len(v)-len(b)
        x = q[j] = Q(v[-1], b[-1])
        for i, y in enumerate(b):
            v[j+i] -= x*y
        v = trim(v)
    return trim(q), v


def exact_quotient(a, b):
    q, r = divmod_poly(a, b)
    if any(r):
        raise ArithmeticError("nonzero polynomial remainder")
    return primitive(q)


def poly_gcd(a, b):
    while any(b):
        a, b = b, primitive(divmod_poly(a, b)[1])
    return primitive(a)


def squarefree(a):
    f = primitive(a)
    g = poly_gcd(f, [i*t for i, t in enumerate(f)][1:])
    w = exact_quotient(f, g)
    j = 1
    while len(w) > 1:
        common = poly_gcd(w, g)
        h = exact_quotient(w, common)
        if len(h) > 1:
            yield j, h
        w, g = common, exact_quotient(g, common)
        j += 1


def cmul(u, v):
    x, y = u
    a, b = v
    return x*a-y*b, x*b+y*a


def quotient(u, v, s):
    x, y = u
    a, b = v
    d = a*a+b*b
    return ((x*a+y*b)*s//d, (y*a-x*b)*s//d)


def seeds(f, s, phase):
    """One circle per edge of the log-coefficient upper hull."""
    hull = []
    for j, c in enumerate(f):
        if not c:
            continue
        p = log(abs(c), 2)
        while len(hull) >= 2:
            a, u = hull[-2]
            b, v = hull[-1]
            if (v-u)*(j-b) > (p-v)*(b-a):
                break
            hull.pop()
        hull.append((j, p))
    points = []
    for (i, u), (j, v) in zip(hull, hull[1:]):
        n = j-i
        e = (u-v)/n
        exponent = int(e)
        r = 2.0**(e-exponent)
        for k in range(n):
            theta = (k+phase)*2*pi/n
            def component(x):
                a, b = (r*x).as_integer_ratio()
                return (s*a << max(exponent, 0))//(b << max(-exponent, 0))
            points.append((component(cos(theta)), component(sin(theta))))
    return points


def aberth(f, bits, phase=0.31):
    """Simultaneous fixed-point Aberth iterations. Output needs validation."""
    if not f[0]:
        return [(0, 0)] + aberth(f[1:], bits, phase)
    if len(f) == 1:
        return []
    b = bits+max(100, 3*len(f))
    s = 1 << b
    if len(f) == 2:
        return [((-f[0]*(1 << bits))//f[1], 0)]
    if len(f) == 3 and f[1] == 0:
        # Large roots can make all interactions on the fixed reciprocal
        # mesh round to zero. These proposals need only integer arithmetic.
        w = abs(f[0]) << (2*bits)
        a = isqrt(w//f[2])
        a += int(4*w >= (2*a+1)**2*f[2])
        return [(-a, 0), (a, 0)] if f[0] < 0 else [(0, -a), (0, a)]
    z = seeds(f, s, phase)
    for _ in range(120+2*len(f)):
        biggest = 0
        for i, (x, y) in enumerate(z):
            p, q, u, v = f[-1]*s, 0, 0, 0
            for c in f[-2::-1]:
                u, v = ((u*x-v*y) >> b)+p, ((u*y+v*x) >> b)+q
                p, q = ((p*x-q*y) >> b)+c*s, (p*y+q*x) >> b
            re, im = 0, 0
            for j, (xx, yy) in enumerate(z):
                if i != j:
                    a, d = quotient((s, 0), (x-xx, y-yy), s)
                    re += a
                    im += d
            m, n = cmul((p, q), (re, im))
            dx, dy = quotient((p, q), (u-(m >> b), v-(n >> b)), s)
            z[i] = (x-dx, y-dy)
            biggest = max(biggest, abs(dx), abs(dy))
        if biggest < (1 << (b-bits-6)):
            break
    unit = s >> bits
    return [((x+unit//2)//unit, (y+unit//2)//unit) for x, y in z]


def translated(f, x, y, scale):
    """Translate into B^n f((x+iy+h)/B) in ascending powers of h."""
    a = [(f[-1], 0)]
    b = 1
    for c in f[-2::-1]:
        b *= scale
        t = [cmul(v, (x, y)) for v in a]+[(0, 0)]
        t[0] = (t[0][0]+b*c, t[0][1])
        for j, (u, v) in enumerate(a):
            t[j+1] = (t[j+1][0]+u, t[j+1][1]+v)
        a = t
    return a


def rouche(f, x, y, scale):
    """The linear term dominates on the circle |h|=4."""
    a = translated(f, x, y, scale)
    return 4*max(map(abs, a[1])) > sum(
        (abs(u)+abs(v)) << (2*j) for j, (u, v) in enumerate(a) if j != 1)


def expanded(disks):
    for x, y in disks:
        yield x, y
        if y:
            yield x, -y


def separated(points):
    return all((x-a)**2+(y-b)**2 > 64
               for j, (x, y) in enumerate(points) for a, b in points[:j])


def not_excluded(f, x, y, depth):
    """Grid cell of half-side 2^(-depth) about (x+iy) times this step."""
    b = 1 << max(0, depth)
    u = 1 << max(0, -depth)
    a = translated(f, x*u, y*u, b)
    # The circle of radius twice the half-side contains the square.
    # Strict domination of the constant term proves nonvanishing.
    tail = 0
    for re, im in reversed(a[1:]):
        tail = (tail+abs(re)+abs(im))*(2*u)
    return max(map(abs, a[0])) <= tail


def try_disks(cells, layers, depth):
    """Allow more than one candidate per root. Accept only a full disjoint proof."""
    out, accepted = [], []
    for candidates, (power, f) in zip(cells, layers):
        upper = []
        count = 0
        for x, y in candidates:
            if y <= 4:
                y = 0
            if any((x-u)**2+(y-v)**2 <= 64 for u, v in accepted):
                continue
            if not rouche(f, x, y, 1 << depth):
                continue
            if not y and power % 2:
                raise ValueError("a real root has odd multiplicity")
            upper.append([x, y])
            accepted.append((x, y))
            count += 1
            if y:
                accepted.append((x, -y))
                count += 1
            if count == len(f)-1:
                break
        if count != len(f)-1:
            return None
        out.append(dict(power=power, coef=f, centers=sorted(upper)))
    return dict(bits=depth, layers=out)


def subdivision(layers, bits):
    """Complete dyadic fallback after the bounded Aberth attempts.

    A Cauchy box covers all roots. Retain only upper cells and their
    real boundary since the factors have real coefficients. A surviving
    cell lies within 8*d half-sides of some root, by expanding the
    factored polynomial about the center. Each layer therefore has
    O(d^3) active cells. Squarefreeness eventually guarantees disjoint
    radius-four disks passing the same inclusion test as fast proposals.
    """
    bound = max((max(map(abs, f[:-1]))//f[-1] for _, f in layers), default=0)
    depth = -(bound+1).bit_length()
    cells = [[(0, 0)] for _ in layers]
    while True:
        depth += 1
        for j, (_, f) in enumerate(layers):
            children = []
            for x, y in cells[j]:
                for a in (2*x-1, 2*x+1):
                    for b in (2*y-1, 2*y+1):
                        if b >= 0 and not_excluded(f, a, b, depth):
                            children.append((a, b))
            if not children:
                raise ArithmeticError("lost a nonconstant layer during subdivision")
            cells[j] = children
        if depth >= bits and (depth-bits) % 8 == 0:
            proof = try_disks(cells, layers, depth)
            if proof is not None:
                return proof


def isolate(poly, bits=128, attempts=4):
    """Return a proof of the root list, or fail closed. Real multiplicities must be even."""
    if type(bits) is not int or bits < 4:
        raise ValueError("at least four root bits required")
    if not poly or poly[-1] <= 0 or len(poly) % 2 == 0:
        raise ValueError("expected even degree and positive leading coefficient")
    layers = list(squarefree(poly)) if len(poly) > 1 else []
    for i in range(attempts):
        precision = bits << i
        out, all_points = [], []
        for m, f in layers:
            try:
                points = aberth(f, precision, (0.31, 0.19, 0.43)[i % 3])
            except (ZeroDivisionError, OverflowError):
                break
            upper = sorted((x, y) for x, y in points if y >= 0)
            full = list(expanded(upper))
            if len(full) != len(f)-1 or not separated(all_points+full):
                break
            if not all(rouche(f, x, y, 1 << precision) for x, y in upper):
                break
            if m % 2 and any(y == 0 for _, y in upper):
                raise ValueError("a real root has odd multiplicity")
            out.append(dict(power=m, coef=f, centers=[list(p) for p in upper]))
            all_points.extend(full)
        else:
            return dict(bits=precision, layers=out)
    return subdivision(layers, bits)


def objects(proof):
    """Objects are indivisible conjugate-pair or double-real-root contributions."""
    return [(x, y) for part in proof["layers"] for x, y in part["centers"]
            for _ in range(part["power"] if y else part["power"]//2)]
