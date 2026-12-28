"""Root proposals and disjoint disks for exact polynomial factorizations.

Only generation of starting points requires NumPy. The exact verifier has
no external dependencies and never calls a numerical root finder.
"""
from math import gcd, isqrt
from poly import Q, add, common, natural, power, primitive, require, scale, sub, to_cheb, trim


def divide(f, g):
    a = list(f)
    quot = [0]*(len(f)-len(g)+1)
    while len(a) >= len(g) and any(a):
        j = len(a)-len(g)
        quot[j] = Q(a[-1], g[-1])
        a = sub(a, [0]*j+scale(g, quot[j]))
    require(not any(a), "nonzero remainder")
    return primitive(quot)


def coprime_part(f, g):
    """Primitive pseudo-remainder sequence over Z."""
    while any(g):
        if len(g) == 1:
            return [1]
        while len(f) >= len(g) and any(f):
            t = gcd(f[-1], g[-1])
            r = sub(scale(f, g[-1]//t), [0]*(len(f)-len(g))+scale(g, f[-1]//t))
            f = primitive(r)
        f, g = g, f
    return primitive(f)


def squarefree_mod(f):
    """Degree-preserving squarefree reduction certifies squarefreeness over Q.

    Failure to certify just invokes exact integer pseudo-division.
    """
    p = 65537
    if f[-1] % p == 0:
        return False
    v = [c % p for c in f]
    w = [(j*v[j]) % p for j in range(1, len(v))]

    def strip(a):
        while a and not a[-1]:
            a.pop()
        return a

    while strip(w):
        inv = pow(w[-1], -1, p)
        while len(v) >= len(w):
            s = v[-1]*inv % p
            offset = len(v)-len(w)
            for i, x in enumerate(w):
                v[i+offset] = (v[i+offset]-s*x) % p
            strip(v)
        v, w = w, v
    return len(v) == 1


def layers(p):
    f = primitive(p)
    d = [i*f[i] for i in range(1, len(f))]
    if not d:
        return
    if squarefree_mod(f):
        yield 1, f
        return
    g = coprime_part(f, d)
    w = divide(f, g)
    j = 1
    while len(w) > 1:
        y = coprime_part(w, g)
        if len(w) > len(y):
            yield j, divide(w, y)
        w, g = y, divide(g, y)
        j += 1


def starts(f, basis):
    if len(f) == 2:
        return [complex(-Q(f[0], f[1]))]
    if not f[0]:
        return [0j]+starts(f[1:], basis)
    import numpy as np
    c = f if basis == "power" else to_cheb(f)
    size = max(map(abs, c))
    z = np.array([float(Q(x, size)) for x in c])
    routine = (np.polynomial.polynomial.polyroots if basis == "power" else
               np.polynomial.chebyshev.chebroots)
    return list(map(complex, routine(z)))


def quadratic_seeds(c, b, a, bits):
    """Real and imaginary parts as rationals, even when the gap rounds to zero in binary64."""
    disc = Q(b*b-4*a*c)
    center = -Q(b, 2*a)
    work = bits+32
    num = abs(disc.numerator) << (2*work)
    length = Q(isqrt(num//disc.denominator), 1 << work)/(2*abs(a))
    if disc < 0:
        return [(center, -length), (center, length)]
    return [(center-length, 0), (center+length, 0)]


def pair_seeds(f, guesses, bits):
    """Retry numerical roots on the real axis in pairs, using exact local Taylor data.

    Used only as a fallback when an entire layer has to be nonreal.
    A negative local discriminant gives Newton two nonreal starting points.
    The same residual and isolation tests still apply.
    """
    real = sorted(Q(z.real) for z in guesses if not z.imag)
    if not real or len(real) % 2:
        raise ArithmeticError("no real pairs to lift")
    points = [(Q(z.real), Q(z.imag)) for z in guesses if z.imag]
    for left, right in zip(real[::2], real[1::2]):
        t = (left+right)/2
        # Move into the valley even if its center is not a binary64 number.
        scale = 1 << (bits+40)
        for _ in range(bits.bit_length()+3):
            c, b, a = Q(f[-1]), Q(0), Q(0)
            for coeff in f[-2::-1]:
                c, b, a = c*t+coeff, b*t+c, a*t+b
            if not a or b*b < 4*a*c:
                break
            nxt = Q(round(scale*(t-b/(2*a))), scale)
            if nxt == t:
                break
            t = nxt
        if not a or b*b >= 4*a*c:
            raise ArithmeticError("no nonreal Taylor pair")
        points.extend((x+t, y) for x, y in quadratic_seeds(c, b, a, bits))
    return points


def refine(f, z, bits):
    """Fixed-point Newton. The isolation test is the acceptance criterion."""
    n = len(f)-1
    work = bits+max(72, 4*n)
    s = 1 << work
    # Scaling a binary float by a very large power of two via a float
    # product overflows even at a unit root. Convert before the shift.
    u, v = z if isinstance(z, tuple) else (z.real, z.imag)
    x, y = round(s*Q(u)), round(s*Q(v))
    for _ in range(50+2*n+bits):
        u, v, a, b = f[-1]*s, 0, 0, 0
        for ci in f[-2::-1]:
            a, b = u+((x*a-y*b) >> work), v+((x*b+y*a) >> work)
            u, v = ci*s+((x*u-y*v) >> work), (x*v+y*u) >> work
        den = a*a+b*b
        if den == 0:
            raise ArithmeticError("Newton derivative vanished")
        dx, dy = (u*a+v*b)*s//den, (v*a-u*b)*s//den
        x, y = x-dx, y-dy
        if abs(dx)+abs(dy) < 1 << (work-bits-10):
            break
    unit = 1 << (work-bits)
    return (x+unit//2)//unit, (y+unit//2)//unit


def residual(f, z, base):
    x, y = z
    u, v, s = f[-1], 0, 1
    for c in f[-2::-1]:
        s *= base
        u, v = x*u-y*v+s*c, x*v+y*u
    return u*u+v*v


def sample_layer(f, bits, basis):
    n = len(f)-1
    if n == 1:
        pts = [(round(-Q(f[0], f[1])*(1 << bits)), 0)]
    elif n == 2:
        pts = [(round(x*(1 << bits)), round(y*(1 << bits)))
               for x, y in quadratic_seeds(*f, bits)]
    else:
        guesses = starts(f, basis.removeprefix("pair-"))
        if basis.startswith("pair-"):
            guesses = pair_seeds(f, guesses, bits)
        pts = sorted(refine(f, z, bits) for z in guesses)
    rad = 8*n
    if len(pts) != n or sorted((x, -y) for x, y in pts) != pts:
        raise ArithmeticError("nonconjugate numerical roots")
    upper = []
    for i, (x, y) in enumerate(pts):
        if y < 0:
            continue
        err = residual(f, (x, y), 1 << bits)
        denom = f[-1]**2
        for j, (a, b) in enumerate(pts):
            if j == i:
                continue
            delta = (a-x)**2+(b-y)**2
            if delta <= (2*rad)**2:
                raise ArithmeticError("unseparated root disks")
            denom *= delta
        if n*n*err > rad*rad*denom:
            raise ArithmeticError("residual too large")
        upper.append([x, y, rad if err else 0])
    return upper


def isolate(p, bits=116):
    require(p[-1] > 0 and len(p) % 2 == 1, "positive leading term and even degree required")
    proof = []
    for j, f in layers(p):
        issue = None
        methods = ["chebyshev", "power"] if len(f) > 3 else ["direct"]
        if j % 2 and len(f) > 3:
            methods.extend(["pair-chebyshev", "pair-power"])
        for precision in (bits, 2*bits):
            for basis in methods:
                try:
                    pts = sample_layer(f, precision, basis)
                    issue = None
                    break
                except (ArithmeticError, ValueError) as e:
                    issue = str(e)
            if issue is None:
                break
        if issue is not None:
            raise ArithmeticError(f"no root certificate for layer {j}: {issue}")
        require(j % 2 == 0 or all(y for _, y, _ in pts), "odd real multiplicity")
        proof.append({"f": f, "multiplicity": j, "precision": precision, "upper": pts})
    return proof


def unpack(proof):
    for layer in proof:
        m, b = layer["multiplicity"], 1 << layer["precision"]
        for x, y, r in layer["upper"]:
            yield from [(Q(x, b), Q(y, b), Q(r, b))] * (m if y else m//2)
