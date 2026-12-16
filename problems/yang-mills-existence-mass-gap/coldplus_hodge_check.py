"""Noncommuting prefix and exact scale checks for low-action bridges."""
from fractions import Fraction as Q
from math import atan2, sin, cos, sqrt
from random import Random


def mul(u, v):
    a, b, c, d = u
    x, y, z, w = v
    return (a*x-b*y-c*z-d*w, a*y+b*x+c*w-d*z,
            a*z-b*w+c*x+d*y, a*w+b*z-c*y+d*x)


def inv(u):
    a, b, c, d = u
    return a, -b, -c, -d


def power(u, t):
    a, *v = u
    length = sqrt(sum(x*x for x in v))
    if not length:
        assert a > 0
        return (1., 0., 0., 0.)
    theta = atan2(length, a)*t
    return cos(theta), *(x*sin(theta)/length for x in v)


def dist2(u, v):
    return sum((a-b)**2 for a, b in zip(u, v))


def random_unit(rng):
    u = [rng.gauss(0, 1) for _ in range(4)]
    norm = sqrt(sum(x*x for x in u))
    return tuple(a/norm for a in u)


def prefixes(R, rng):
    eye = (1., 0., 0., 0.)
    A = random_unit(rng)
    V = [random_unit(rng) for _ in range(R)]
    Qs = [eye]
    for v in V:
        Qs.append(mul(Qs[-1], v))
    P = Qs[-1]

    def F(t):
        return mul(power(A, -t), power(mul(A, inv(P)), t))

    count = 0
    for j in range(5):
        t = j/4
        prod = eye
        wrong = eye
        for i in range(R):
            a, b = F(t*i/R), F(t*(i+1)/R)
            corrected = mul(mul(inv(Qs[i]), mul(inv(a), b)), Qs[i+1])
            prod = mul(prod, corrected)
            assert dist2(prod, mul(b, Qs[i+1])) < 1e-23
            wrong = mul(wrong, mul(mul(inv(Qs[i]), mul(b, inv(a))), Qs[i+1]))
            if j == 0:
                assert dist2(corrected, V[i]) < 1e-23
            count += 1
        if j == 4:
            assert dist2(prod, eye) < 1e-23
            if R > 1:
                assert dist2(wrong, eye) > 1e-12
    return count


def scales():
    n = 0
    for R in (1, 2, 4, 8, 16):
        for u in (4, 8, 32):
            a = R*u
            beta = a**8
            W = a**4*R
            delta = Q(1, a**4)+Q(1, a**3*R)
            for v in (0, Q(1, beta), Q(1, beta**2), Q(1, R**4), R**4*delta, 1, 4):
                c = R*delta+v/Q(R**3)
                d = beta*v/Q(R)
                # Optimize c*m+d/m on m in [beta^1/4,W].
                m = max(a*a, min(W, int(sqrt(d/c))))
                assert R**2 <= m <= W
                cost = c*m+d/m
                assert (cost-2*c*a*a <= 0 or (cost-2*c*a*a)**2 <= 16*c*d)
                assert m*m <= beta*R**2
                n += 1
    return n


if __name__ == "__main__":
    rng = Random(25849)
    count = sum(prefixes(r, rng) for _ in range(3) for r in (1, 2, 3, 8, 20))
    print(f"{count} SU(2) prefixes, 12 rejected reversals, {scales()} rational scales")
