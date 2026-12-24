"""Additional explicit entropy, support and continuity controls, in nats."""

from fractions import Fraction as F
from math import isqrt
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import h0, check, Q, TARGET


def lin(*terms):
    lo = hi = F(0)
    for w, (a, b) in terms:
        lo += min(w * a, w * b)
        hi += max(w * a, w * b)
    check(lo <= hi, "reversed interval")
    return lo, hi


@cache
def ln_reduced(p):
    check(1 <= p <= 2, "reduction")
    d = (p - 1) / (p + 1)
    return tuple(2 * d * h0(d * d, i) for i in (False, True))


LOG2 = ln_reduced(F(2))
ZERO = (F(0), F(0))


def plog(p):
    if not p:
        return ZERO
    check(0 < p <= 1, "probability")
    n = 0
    while p * 2**n < 1:
        n += 1
    return lin((-p, ln_reduced(p * 2**n)), (n * p, LOG2))


@cache
def ent(u):
    u = F(u)
    return lin((1, plog((1 + u) / 2)), (1, plog((1 - u) / 2)))


def qubit(norm_squared):
    check(0 <= norm_squared <= 1, "physical qubit")
    k = isqrt(int(norm_squared * Q * Q))
    high = k + int(k * k < norm_squared * Q * Q)
    # Binary entropy decreases along the positive radius.
    return ent(F(high, Q))[0], ent(F(k, Q))[1]


def score(cols):
    check(sum(w for w, _ in cols) == 1, "normalization")
    joint = [(p * (1 + u) / 2, p * (1 - u) / 2) if p else (F(0), F(0)) for p, u in cols]
    check(all(min(a, b) >= 0 for a, b in joint), "negative probability")
    mu = sum(a - b for a, b in joint)
    v = sum((a - b) ** 2 / (a + b) for a, b in joint if a + b) - mu * mu
    if v == 0:
        return mu, v, ZERO
    terms = [(1, ent(mu))] + [
        (-a - b, ent((a - b) / (a + b))) for a, b in joint if a + b
    ]
    mi = lin(*terms)
    check(mi[1] <= v / (1 - mu * mu), "chi square")
    return mu, v, mi


def gap(name, R, Z, iq):
    x, a2, mx = score(R)
    z, b2, mz = score(Z)
    check(0 <= x <= z and x * x + z * z <= 1, "means")
    nats = lin((1, iq), (-1, mx), (-1, mz))
    crossed = z * z * a2 + x * x * b2
    lam = TARGET / 2 * x * x * (1 - z * z)
    check(nats[0] >= TARGET / 2 * crossed and (1 + lam) * nats[0] >= lam * iq[1], name)
    print(name, "x,z, a^2,b^2", x, z, a2, b2, "gap (bits) ~", float(nats[0] / LOG2[1]))
    return nats, crossed


F3 = F(1, 3)


def flat(x):
    return [(F3, x)] * 3


# |A><A| x |q><q|, q=(0,1,-1)/sqrt(2) orthogonal to both first qutrit vectors.
for x, z in [(F(3, 5), F(4, 5)), (F(0), F(1)), (F(0), F(0))]:

    def empty(u):
        return [(0, None), (F(1, 2), u), (F(1, 2), u)]

    gap("product", empty(x), empty(z), ZERO)

# Z-classical record with the third Q column missing.
record = [(F(3, 4), F(1)), (F(1, 4), F(-1)), (0, None)]
z, b2, iz = score(record)
check((z, b2) == (F(1, 2), F(3, 4)) and iz == ent(z), "record")
check(
    z * z * b2 > 0 and z * z * score(flat(0))[1] == 0, "uncrossed-weight falsification"
)
print("Exact record has G=0, crossed score 0, uncrossed score", z * z * b2)

# Classical in R with two equally likely pure states (±2/3,1/3,2/3).
# Mix with qubit (1/2,0,0) times the maximally mixed qutrit.
for eps in [F(0), F(1, 10**6), F(1, 10**12)]:
    p = (1 - eps) / 2 + eps / 3
    w = (1 - eps) / 6
    v = (1 - eps) / 3
    u1, u2 = v + eps / 6, -v + eps / 6
    R = [(p, u1 / p), (p, u2 / p), (eps / 3, F(1, 2) if eps else None)]
    iq = lin(
        (1, qubit((eps / 2) ** 2 + 4 * w * w + 4 * v * v)),
        (-p, qubit((u1 * u1 + w * w + v * v) / (p * p))),
        (-p, qubit((u2 * u2 + w * w + v * v) / (p * p))),
        (-eps / 3, ent(F(1, 2))),
    )
    g, c = gap("R-CQ eps=" + str(eps), R, flat(2 * v), iq)
    if eps == 0:
        check(c == F(16, 81), "axis reserve")
        base = g
    else:
        check(
            max(abs(g[0] - base[1]), abs(g[1] - base[0])) < 100 * eps,
            "axis limit control",
        )

# Pure entangled Schmidt state (2 a_0 x |0> + a_1 x |1>)/sqrt(5).
# a_0=(6,1+2i sqrt(3))/7, a_1=(-1+2i sqrt(3),6)/7.
# Off-diagonal X entry (47+4i sqrt(3))/49 in this frame.
R = [(F3, F(k, 245)) for k in (224, -34, -82)]
Z = [(F(4, 5), F(23, 49)), (F(1, 5), -F(23, 49)), (0, None)]
a2 = score(R)[1]
b2 = score(Z)[1]
check(
    a2 == F(8 * (47**2 + 48), 25 * 49**2) and b2 == F(16 * 23**2, 25 * 49**2),
    "Schmidt scores",
)
gap("entangled", R, Z, lin((2, ent(F(3, 5)))))


def f0(x, z):
    return lin((1, ent(x)), (1, ent(z)), (-1, qubit(x * x + z * z)), (-1, LOG2))


def H(s):
    return h0(s, False), h0(s, True)


def bregman(w, v):
    x, z = w
    if w == v:
        return ZERO
    d, e = v[0] - x, v[1] - z
    return lin(
        (1, f0(*v)),
        (-1, f0(*w)),
        (-d * x - e * z, H(x * x + z * z)),
        (d * x, H(x * x)),
        (e * z, H(z * z)),
    )


def signed_secant(w):
    x, z = w
    return lin(
        (1, H(x * x + z * z)), (-1 / (1 - x * z), H(((x - z) / (1 - x * z)) ** 2))
    )


for w in [
    (F(69, 100), F(69, 100)),
    (F(3, 5) - F(1, 10**12), F(4, 5)),
    (F(42854462, 10**8), F(834, 1000)),
]:
    x, z = w
    check(signed_secant(w)[0] > 0, "strict secant")
    for v in [
        w,
        (z, x),
        (F(0), F(1)),
        (-F(1), F(0)),
        (F(3, 5), -F(4, 5)),
        (x - F(1, 10**10), z),
    ]:
        rem = bregman(w, v)
        target = TARGET * ((z * (v[0] - x)) ** 2 + (x * (v[1] - z)) ** 2)
        check(rem[0] >= target, "support test failed")
    print("Contact, swap, boundary and local tangent tests passed at", x, z)

# Symmetry makes the Bregman remainder at the swap equal (z-x)^2*(H-D).
w = (F(1, 5), F(3, 10))
check(signed_secant(w)[1] < 0 and bregman(w, w[::-1])[1] < 0, "false support")
print(
    "Unqualified global tangent rejected at",
    w,
    "swap remainder upper ~",
    float(bregman(w, w[::-1])[1]),
)
