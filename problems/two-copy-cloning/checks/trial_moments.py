"""Check both insertions in the 489 trial terms on the three-cycle strategy.

Adapted from the independent signed-trial review. Arithmetic in the basis
1, s, s^2 is exact. The comparison on a particular strategy is a control
for signs and normalization, separate from the universal inequality.
"""
from fractions import Fraction as F
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
m = json.loads((HERE / "interval-signed.json").read_text())
blob = (HERE.parent / "certificate/expanded/projection.json.gz").read_bytes()
doc = json.loads(gzip.decompress(blob))
lo, hi = (16*F(x)-4 for x in m["strategy_open_interval"])
zero = (0, 0, 0)
tau = (4, 1, 0)


def check(b):
    if not b:
        raise ArithmeticError("trial word comparison failed")


def add(*args):
    return tuple(map(sum, zip(*args, strict=True)))


def scale(x, c):
    return tuple(c*a for a in x)


def mul(x, y):
    p = [0]*5
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            p[i+j] += a*b
    for j in (4, 3):
        p[j-1] += 2*p[j]
        p[j-2] += 17*p[j]
        p[j-3] -= 2*p[j]
    return tuple(p[:3])


def sign(x):
    if x == zero:
        return 0
    l = sum(c*(lo if c >= 0 else hi)**i for i, c in enumerate(x))
    u = sum(c*(hi if c >= 0 else lo)**i for i, c in enumerate(x))
    check(l > 0 or u < 0)
    return 1 if l > 0 else -1


def dot(x, y):
    return add(zero, *(mul(x[j], y[j]) for j in x.keys() & y.keys()))


def exchange(z):
    return (z & 4)//2 + (z & 2)*2 + (z & 1)


I = list(range(8))
P = [0, 1, 2, 4, 7, 5, 6, 3]
Q = [exchange(P[exchange(i)]) for i in I]
gates = [(I, I), (P, Q), (Q, P), (I, I)]


def rows(x):
    a, b = gates[x]
    for e, r, t in product(range(4), range(2), range(2)):
        yield [(i, a[2*((e & x) | (i & (3^x))) + r],
                b[2*((i & x) | (e & (3^x))) + t]) for i in range(4)]


def project(x, v):
    out = {}
    for row in rows(x):
        a = scale(add(*(v.get(j, zero) for j in row)), F(1, 4))
        if a != zero:
            for j in row:
                out[j] = a
    return out


def pauli(mask, i):
    phase = 0
    for j in (0, 1):
        t = (mask >> (2*j)) & 3
        phase += int(t == 2)
        if t in (2, 3) and i & (1 << j):
            phase += 2
        if t in (1, 2):
            i ^= 1 << j
    return i, phase % 4


def apply(v, c, d):
    for player, word in ((1, d), (0, c)):
        for code in reversed(word):
            x, mask = divmod(code, 16)
            p = gates[x][player]
            out = {}
            for (i, *j), coeff in v.items():
                u, k = divmod(p.index(j[player]), 2)
                z, a = pauli(mask, i)
                t, b = pauli(mask, u)
                j[player] = p[2*t+k]
                phase = (b-a) % 4  # conjugate the referee factor
                check(phase in (0, 2))
                out[(z, *j)] = scale(coeff, 1-phase)
            check(len(out) == len(v))
            v = out
    return v


def commutation(c, d):
    s = 1
    for a, b, j in product(c, d, (0, 2)):
        u, v = (a >> j) & 3, (b >> j) & 3
        if u and v and u != v:
            s = -s
    return s


def main():
    check(sha256(blob).hexdigest() == m["projection_sha256"])
    check(len(doc["eigen"]) == 489)
    poly = lambda t: t**3-2*t**2-17*t+2
    check(5 < lo < hi < 6 and poly(lo) < 0 < poly(hi))
    g = [{}, {}, {}, {}]
    for indices, a in [((31, 47), (-2, 2, 0)), ((3, 12, 51, 60), (0, 4, 0)),
                       ((19, 28, 35, 44), (0, -1, 1))]:
        for i in indices:
            x, r = divmod(i, 16)
            for j in list(rows(x))[r]:
                g[x][j] = a
    total = {j: add(*(v.get(j, zero) for v in g)) for j in set().union(*g)}
    h = [project(x, total) for x in range(4)]
    for x in range(4):
        check(project(x, g[x]) == g[x])
        check(h[x] == {j: scale(mul(tau, w), F(1, 4)) for j, w in g[x].items()})
    mass = [dot(v, v) for v in g]
    check(mass == mass[::-1] and sign(mass[0]) == sign(mass[1]) == 1)
    k = F(doc["at"], 10**12)
    moments = trial = altered = zero
    reversed_errors = two_changes = 0
    for (x, y, c, d), reverse, w in doc["eigen"]:
        v = apply(g[y], c, d)
        r = dot(g[x], v)
        left = scale(dot(h[x], v), 16)
        right = scale(dot(g[x], apply(h[y], c, d)), 16)
        check(left == right == scale(mul(tau, r), 4))
        raw = scale(dot(g[y], apply(h[x], c[::-1], d[::-1])), 16)
        check(left == scale(raw, commutation(c, d)))
        reversed_errors += int(reverse and left != raw)
        moments = add(moments, scale(r, 16*w))
        adjust = scale(r, -16*k)
        trial = add(trial, scale(add(left if reverse else right, adjust), w))
        altered = add(altered, scale(add(raw if reverse else right, adjust), w))
        changed = max((x & ~y).bit_count(), (y & ~x).bit_count())
        bound, sq = mul(mass[x], mass[y]), mul(r, r)
        check(sign(add(bound, scale(sq, -4**changed))) >= 0)
        if (x, y) == (1, 2) and sign(add(bound, scale(sq, -16))) < 0:
            two_changes += 1
    check(trial == mul(add(scale(tau, F(1, 4)), (-k, 0, 0)), moments))
    check(trial != zero and trial != altered)
    check(reversed_errors == 19 and two_changes > 0)
    print("All 489 moments, both insertions and the signed sum agree.")
    print("Bare reversal changes", reversed_errors, "terms.")
    print("Charging both changes at 12 fails on", two_changes, "terms.")


if __name__ == "__main__":
    main()
