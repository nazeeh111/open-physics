"""Direct tests of the three-copy proof using exact rational arithmetic where possible.

Run with Python 3.10+ and no third-party packages. The tensor calculations
use complex double precision. The one-index rotation identity, all benchmark
polynomials, and the rational inequalities are also checked exactly.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import acos, atan, cos, pi, prod, sin, sqrt, tan
from random import Random


def close(a, b, eps=1e-10):
    if not (abs(a - b) < eps):
        raise ArithmeticError((a, b))


def unit(u):
    t = sqrt(sum(abs(z) ** 2 for z in u))
    return [z / t for z in u]


def dot(u, v):
    return sum(z.conjugate() * y for z, y in zip(u, v))


def tensor(u, v):
    return [z * y for z in u for y in v]


def normdiff(u, v):
    return sqrt(sum(abs(z - y) ** 2 for z, y in zip(u, v)))


def random_state(n, p, rng):
    return unit(
        [
            complex(rng.gauss(0, 1), rng.gauss(0, 1))
            if (j.bit_count() % 2 == p or p is None)
            else 0
            for j in range(1 << n)
        ]
    )


def gamma(u, i, copy=0, n=None):
    # Direct Jordan-Wigner matrices, with individual copies grouped in the
    # high-to-low tensor order and each copy numbered from low to high bit.
    if n is None:
        n = len(u).bit_length() - 1
    total = len(u).bit_length() - 1
    offset = total - (copy + 1) * n
    if not (offset >= 0 and i <= 2 * n):
        raise ArithmeticError("offset>=0 and i<=2*n")
    if i == 2 * n:
        mask = ((1 << n) - 1) << offset
        return [(-1) ** ((j & mask).bit_count()) * z for j, z in enumerate(u)]
    j = i // 2
    x = (1 << j) << offset
    zmask = (((1 << j) - 1) << offset) | (((1 << (n * copy)) - 1) << (offset + n))
    if i % 2:
        zmask |= x
    phase = 1j if i % 2 else 1
    v = [0] * len(u)
    for a, y in enumerate(u):
        v[a ^ x] = y * phase * (-1) ** ((a & zmask).bit_count())
    return v


def rotate(vec, n, a, b, alphas):
    if not (a < b):
        raise ArithmeticError("a<b")
    for i, t in enumerate(alphas):
        Y = gamma(gamma(vec, i, b, n), i, a, n)
        vec = [cos(t / 2) * x - sin(t / 2) * y for x, y in zip(vec, Y)]
    return vec


def moment(u, v, xs):
    out = 0
    for k in range(0, len(xs) + 1, 2):
        for s in combinations(range(len(xs)), k):
            a = u
            b = v
            for j in reversed(s):
                a = gamma(a, j)
                b = gamma(b, j)
            out += prod(xs[j] for j in s) * dot(u, a).conjugate() * dot(v, b)
    return out / prod(sqrt(1 + x * x) for x in xs)


def contraction(u, z, xs):
    # Compose the individual positive maps on the rank-one decomposition.
    d = len(u)
    rho = [[v * w.conjugate() for w in u] for v in u]
    for i, x in enumerate(xs):
        cols = list(zip(*rho))
        L = list(zip(*(gamma(y, i) for y in cols)))
        R = [[q.conjugate() for q in gamma([v.conjugate() for v in y], i)] for y in L]
        rho = [
            [(1 + x) * a / 2 + (1 - x) * b / 2 for a, b in zip(y, r)]
            for y, r in zip(rho, R)
        ]
    scale = d / prod(sqrt(1 + x * x) for x in xs)
    return [scale * sum(q * v for q, v in zip(y, z)) for y in rho]


def check(n, u, v, alphas):
    d = len(u)
    xs = [tan(a / 2) for a in alphas]
    cs = [cos(a) for a in alphas]
    bs = [atan(c) for c in cs]
    gs = [acos(c * c) for c in cs]
    xg = [tan(g / 2) for g in gs]
    uv = tensor(u, v)
    uvv = tensor(uv, v)
    vv = tensor(v, v)
    value = moment(u, v, xs)
    direct = dot(uv, rotate(uv, n, 0, 1, alphas))
    close(value, direct)
    Avu = contraction(v, u, xs)
    close(dot(u, Avu), value)
    H = dot(Avu, Avu)
    if not (value.real**2 <= H.real + 1e-10):
        raise ArithmeticError("value.real**2<=H.real+1e-10")
    if not (-1e-10 <= value.real <= max(cs) + 1e-10):
        raise ArithmeticError("-1e-10<=value.real<=max(cs)+1e-10")
    left = rotate(rotate(uvv, n, 0, 2, alphas), n, 0, 1, alphas)
    right = rotate(
        rotate(rotate(uvv, n, 1, 2, [-b for b in bs]), n, 0, 1, gs),
        n,
        1,
        2,
        [pi / 2 - b for b in bs],
    )
    close(normdiff(left, right), 0)
    close(dot(uvv, left), H)
    close(normdiff(vv, rotate(vv, n, 0, 1, [pi / 2] * (2 * n))), 0)
    W = rotate(vv, n, 0, 1, bs)
    w = rotate(vv, n, 0, 1, [-b for b in bs])
    parity = (
        1 if all(abs(z) < 1e-13 for i, z in enumerate(v) if i.bit_count() % 2) else -1
    )
    close(normdiff(w, [parity * z for z in gamma(W, 2 * n, 0, n)]), 0)
    # Explicitly separate signed contributions in the last two copies.
    pos = neg = 0
    for j in range(d):
        col = W[j::d]
        for p in (-1, 1):
            y = [z if (-1) ** i.bit_count() == p else 0 for i, z in enumerate(col)]
            Ay = contraction(u, y, xg)
            level = dot(y, Ay)
            if not (level.real >= -1e-12 and abs(level.imag) < 1e-12):
                raise ArithmeticError("level.real>=-1e-12 and abs(level.imag)<1e-12")
            if p == parity:
                pos += level.real
                if not (level.real <= max(c * c for c in cs) * dot(y, y).real + 1e-11):
                    raise ArithmeticError(
                        "level.real<=max(c*c for c in cs)*dot(y,y).real+1e-11"
                    )
            else:
                neg += level.real
    close(pos - neg, H)
    return value.real, neg


def exact():
    # Quaternion basis 1, A, B, C with AB=-C, BC=-A, CA=-B.
    def multiply(a, b):
        s, x, y, z = a
        t, u, v, w = b
        return (
            s * t - x * u - y * v - z * w,
            s * u + x * t - y * w + z * v,
            s * v + y * t - z * u + x * w,
            s * w + z * t - x * v + y * u,
        )

    for k in range(1, 33):
        t = Q(k, 32)
        c = (1 - t * t) / (1 + t * t)
        # Strip the common normalizers. In the Euler product the A term
        # anticommutes with C, so the two C rotations add instead of subtract.
        left = tuple(z / (1 + t * t) for z in multiply((1, -t, 0, 0), (1, 0, -t, 0)))
        right = ((1 + c) / 2, -t / (1 + t * t), -t / (1 + t * t), -(1 - c) / 2)
        if not (left == right):
            raise ArithmeticError("left==right")
        if not ((1 + c * c) / 2 * (1 + c) ** 2 / (2 * (1 + c * c)) == right[0] ** 2):
            raise ArithmeticError("(1+c*c)/2*(1+c)**2/(2*(1+c*c))==right[0]**2")
        if not ((1 + c * c) / 2 * (1 - c) ** 2 / (2 * (1 + c * c)) == right[3] ** 2):
            raise ArithmeticError("(1+c*c)/2*(1-c)**2/(2*(1+c*c))==right[3]**2")
        if not ((1 - c * c) / 4 == right[1] ** 2):
            raise ArithmeticError("(1-c*c)/4==right[1]**2")
        # Uniform paired same and opposite cases at arbitrary sizes.
        if not ((1 + c) / 2 == 1 / (1 + t * t)):
            raise ArithmeticError("(1+c)/2==1/(1+t*t)")
        for N in [1, 2, 9, 56, 127]:
            plus = (1 + t * t) ** N
            minus = (1 - t * t) * (1 + t * t) ** (N - 1)
            if not (minus == c * plus):
                raise ArithmeticError("minus==c*plus")
            if not ((plus + minus) / 2 == (1 + t * t) ** (N - 1)):
                raise ArithmeticError("(plus+minus)/2==(1+t*t)**(N-1)")
    print("Exact one-index rotation coefficients and paired polynomials passed.")


def weight_sectors(z):
    # Reuse each matrix-vector product along a subset tree. Even and odd
    # degrees of the same operator agree in odd size only after complementation.
    n = len(z).bit_length() - 1
    m = 2 * n + 1
    out = [0.0] * (m + 1)

    def visit(a, last, k):
        if k % 2 == 0:
            out[k] += abs(dot(z, a)) ** 2
        for i in range(last):
            visit(gamma(a, i), i, k + 1)

    visit(z, m, 0)
    return out


def check_odd(n, rng):
    d = 1 << n
    for z in [random_state(n, None, rng), [1] + [0] * (d - 1)]:
        sectors = weight_sectors(z)
        for x in (0, 0.04, 0.3, 0.621, 0.9, 1):
            odd = sum(t * x**k for k, t in enumerate(sectors)) / (1 + x * x) ** n
            if not (odd.real <= 1 + 1e-11):
                raise ArithmeticError("odd.real<=1+1e-11")
            if z[0] == 1:
                close(odd, 1)
            if x in (0, 1):
                close(odd, 1)
    print(f"Odd direct moments on {2 * n + 1} generators passed.")


def main():
    exact()
    r = Random(7291)
    leakage = 0
    cases = 0
    for n in (1, 2, 3, 4):
        for p in (0, 1):
            u = random_state(n, p, r)
            v = random_state(n, 1 - p, r)
            for a in [0, 0.41, pi / 4, 1.41, pi / 2, None]:
                angles = (
                    [a] * (2 * n)
                    if a is not None
                    else [r.random() * pi / 2 for _ in range(2 * n)]
                )
                _, neg = check(n, u, v, angles)
                leakage = max(leakage, neg)
                cases += 1
        a = [1] + [0] * ((1 << n) - 1)
        b = [0, 1] + [0] * ((1 << n) - 2)
        for t in (0.018, 0.45, 0.87):
            c = (1 - t * t) / (1 + t * t)
            close(moment(a, a, [t] * (2 * n)), 1)
            close(moment(a, b, [t] * (2 * n)), c)
        print(
            f"M={2 * n} passed rotations, signed overlap and both parity assignments.",
            flush=True,
        )
    if not (leakage > 1e-5):
        raise ArithmeticError("leakage>1e-5")
    print(
        f"{cases} direct three-copy cases. Largest subtracted contribution {leakage:.8f}."
    )
    for n in range(1, 7):
        check_odd(n, r)


if __name__ == "__main__":
    main()
