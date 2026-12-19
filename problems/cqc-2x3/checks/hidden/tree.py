"""Third verification by rational function bounds, matching the Lean tree."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache


def need(claim):
    if not claim:
        raise AssertionError("certificate failed")


A, C = Q(790674, 10**6), Q(790681, 10**6)
P = [114064, 1202984, 1922874, 572519, 16384]
G = [40320, 725760, 1905120, 1058400, 99225]
R = [560, 42472, 125634, 54511, 2048]
J = [0, 20160, 105840, 88200, 11025]


def poly(a, t):
    v = 0
    for x in reversed(a):
        v = v*t+x
    return v


def residual(a, b, t):
    def der(p):
        return sum(j*p[j]*t**(j-1) for j in range(1, len(p)))
    p, q = poly(a, t), poly(b, t)
    return q*q-t*((p-2*(1-t)*der(a))*q+2*(1-t)*p*der(b))


@cache
def bounds(s):
    h = 1-s
    need(0 <= s <= 1)
    pl, ql, pu, qu = (poly(v, h) for v in (P, G, R, J))
    lo = pl/ql
    hi = pu/qu if h else None
    dl = poly([19600, 82968, 45534, 2048], h)/(2*poly(J[1:], h))
    du = poly([40320, 652016, 1354152, 489678, 16384], h)/(2*ql)
    el = poly([80640, 1411200, 3265392, 1319736, 49152], h)/(4*ql)
    eu = poly([40320, 193200, 120696, 6144], h)/(4*poly(J[1:], h))
    need(2*s*du == 1-h*lo and (not h or 2*s*dl == 1-h*hi))
    need(2*s*eu == 1-3*h*dl and 2*s*el == 1-3*h*du)
    need(Q(1, 3) <= dl <= du <= Q(1, 2))
    need(Q(2, 5) <= el <= eu <= Q(1, 2))
    return lo, hi, dl, du, el, eu


def axis(s):
    l, _, _, d, e, _ = bounds(s)
    return l-C-4*s*d*d/((1-s)*d+2*s*e)


def patch(p, P1, b, B):
    s, t = p+(1-p)*b, P1+(1-P1)*B
    f, _, d, _, e, _ = bounds(s)
    _, _, _, D, _, E = bounds(t)
    _, r, v, _, _, _ = bounds(b)
    _, h, _, V, _, W = bounds(B)
    x = d**2/((1-P1)*d+2*P1*E)
    X = D**2/((1-p)*D+2*p*e)
    y = d*e/((1-P1)*d+2*P1*e)
    m, n = d-C*(1-p)*V, y-C*(1-p)*W
    S = min((1-z)*m+2*z*n for z in (b, B))
    j = 4*(1-p)*max((x-C*V)**2, (X-A*v)**2)
    u = max(f-C*r, (1-C)*f+C*(bounds(p)[0]-1))
    if S <= 0:
        return 0
    if (u-4*P1*X)*S > B*j:
        return 1
    if B == 1:
        return 0
    R0 = max(0, axis(s) if d >= Q(3, 8) else 0, axis(t) if D <= Q(3, 8) else 0)
    k = 4*(1-P1)*d**3/(((1-t)*D+2*t*E)*((1-P1)*D+2*P1*E))-C*(h-1)/B
    return 2 if all(R0*S+z*(k*S-j) >= 0 for z in (b, B)) else 0


def check():
    for t in range(10):
        need(residual(P, G, t) == 1625702400*(1-t)**9)
        need(residual(R, J, t) == -22579200*t*(1-t)**8)
    a, b = Q(48454, 100000), Q(48455, 100000)
    need(bounds(a)[3] < Q(3, 8) < bounds(b)[2])
    need(A*(1-a)*(1+3*a) < 1 < C*(1-b)*(1+3*b))
    print("Polynomial identities and root bounds passed.", flush=True)
    stack, leaves = [(0, 0, 0)], Counter()
    samples = {}
    while stack:
        i, j, k = stack.pop()
        z = Q(1, 2**k)
        m = patch(i*z, (i+1)*z, j*z, (j+1)*z)
        if m:
            leaves[k, m] += 1
            samples.setdefault((k, m), (i, j))
            continue
        need(k < 7)
        stack.extend((2*i+u, 2*j+v, k+1) for u in (0, 1) for v in (0, 1))
    need(sum(n*Q(1, 4**k) for (k, _), n in leaves.items()) == 1)
    print("Depth, first test, second test")
    for k in range(8):
        print(k, leaves[k, 1], leaves[k, 2])
    print(sum(leaves.values()), "squares with total area one")
    print("Pairs of sample indices", sorted(samples.items()))


if __name__ == "__main__":
    check()
