"""Second replay for the two qubit examples. Uses neither the affine compiler nor a solver."""

import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check(ok, why):
    if not ok:
        raise ValueError(why)


def add(a, b, k=1):
    return [[x + k * y for x, y in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)]


def transpose(a):
    return [list(row) for row in zip(*a, strict=True)]


def join(rows):
    return [[z for m in row for z in m[i]] for row in rows for i in range(2)]


def dot(a, b):
    return sum(x * y for r, s in zip(a, b, strict=True) for x, y in zip(r, s, strict=True))


def multiply(a, b):
    cols = transpose(b)
    return [[sum(x * y for x, y in zip(r, s, strict=True)) for s in cols] for r in a]


def eye(c, n=2):
    return [[c if i == j else 0 for j in range(n)] for i in range(n)]


def positive(a):
    """Check every coefficient of det(tI+A) by Newton identities."""
    n = len(a)
    check(a == transpose(a), "not symmetric")
    powers = [0]
    b = eye(1, n)
    p = [1]
    for k in range(1, n + 1):
        b = multiply(b, a)
        powers.append(sum(b[j][j] for j in range(n)))
        term = sum((-1) ** (i + 1) * p[k - i] * powers[i] for i in range(1, k + 1))
        p.append(Q(term, k))
    return min(p) >= 0


def constraints(plane, vector):
    """Recompute the matrices from the example formulas, in real coordinates."""
    it = iter(vector)
    v = Q(next(it))
    noise = 1 - v

    def sym(n):
        m = eye(0, n)
        for i in range(n):
            m[i][i] = next(it)
            for j in range(i):
                m[i][j] = m[j][i] = next(it)
        return m

    # Order of joint cells is endpoint, first mixed bit, second mixed bit.
    joint = [None] * 16
    for j in (3, 5, 6, 7, 9, 10, 11, 13, 14, 15):
        joint[j] = sym(2)
    # Endpoint is a qubit transmitted on wire 2 with zero on wire 1.
    # Alice's wire 2 at the mixed question is always zero.
    joint[1] = eye(noise / 2)
    # At wire 1 the two examples measure a fair coin or the Hadamard basis.
    joint[2] = eye(Q(1, 2)) if plane else [[Q(1, 2), -v / 2], [-v / 2, Q(1, 2)]]
    for j in (3, 5, 7, 9, 11, 13, 15):
        joint[1] = add(joint[1], joint[j], -1)
    for j in (3, 6, 7, 10, 11, 14, 15):
        joint[2] = add(joint[2], joint[j], -1)
    for u in range(4):
        out = eye(noise / 4)
        if u < 2:
            out[u][u] += v
        for j in (1, 2, 3):
            out = add(out, joint[4 * u + j], -1)
        joint[4 * u] = out
    answer = list(joint)
    if plane:
        c = [[4 * v / 10, 3 * v / 10], [3 * v / 10, -4 * v / 10]]
        by_sign = [[], []]
        for t in (0, 1):
            k = sym(4)
            answer.append(k)
            c = add(c, [row[2:] for row in k[:2]], -1)
            for s in (0, 1):
                m = eye(0)
                for offset in (0, 1, 8, 9):
                    m = add(m, joint[4 * t + 2 * s + offset])
                by_sign[s].append(
                    add(m, [row[2 * s : 2 * s + 2] for row in k[2 * s : 2 * s + 2]], -1)
                )
        A, B = by_sign
        a, b = add(*A), add(*B)

        def free():
            return [[next(it), next(it)], [next(it), next(it)]]

        def edge(value):
            k = next(it)
            return add(value, [[0, k], [-k, 0]])

        xv, xz = free(), free()
        xu, vz = edge(add(*A, -1)), edge(add(*B, -1))
        w = sym(2)
        zy = edge(add([[x / 8 for x in row] for row in b], w, -1))
        answer += [
            w,
            join([[a, xu, xv], [transpose(xu), a, c], [transpose(xv), transpose(c), b]]),
            join([[a, xv, xz], [transpose(xv), b, vz], [transpose(xz), transpose(vz), b]]),
            join([[a, xz, c], [transpose(xz), b, zy], [transpose(c), transpose(zy), b]]),
        ]
    check(next(it, None) is None, "extra coordinates")
    return answer + [[[v]], [[1 - v]]]


def root_box(n):
    d = 10**30
    k = isqrt(n * d * d)
    return Q(k, d), Q(k + 1, d)


def check_visibility(plane, lo, hi):
    if not plane:
        check(lo <= Q(2, 3) <= hi, "wrong Pauli interval")
        return
    # cos²(r/4) / cos²((phi-r/2)/2), cos(r)=3/4, cos(phi)=4/5.
    a, b = root_box(14)
    c, d = root_box(2)
    check(lo * lo < (1 + a / 4) / (1 + b / 5 + 3 * d / 20), "lower endpoint exceeds formula")
    check(hi * hi > (1 + b / 4) / (1 + a / 5 + 3 * c / 20), "upper endpoint below formula")


def replay(plane):
    path = HERE / ("plane-bounds.json" if plane else "incompatible-bounds.json")
    obj = json.loads(path.read_text(encoding="utf-8"))
    check(
        obj["player"] == "alice" and obj["cuts"] == (["1/8", "1"] if plane else ["1", "1"]),
        "wrong settings",
    )
    proof = obj["certificate"]
    scale, point, roots = proof["scale"], proof["point"], proof["squares"]
    check(type(scale) is int and scale > 0 and point[0] == scale, "bad scale")
    check(all(type(x) is int for x in point), "non-integer point")
    v = [Q(x, scale) for x in point[1:]]
    check(all(positive(m) for m in constraints(plane, v)), "primal assertion")
    check(all(type(t) is int for g in roots for r in g for t in r), "non-integral square")
    weights = [multiply(g, transpose(g)) for g in roots]

    def residual(a):
        return sum(dot(w, l) for w, l in zip(weights, constraints(plane, a), strict=True))

    zero = [Q(0)] * len(v)
    base = residual(zero)
    coeffs = []
    for i in range(len(v)):
        e = zero.copy()
        e[i] = Q(1)
        coeffs.append(residual(e) - base)
    check(coeffs[0] < 0, "dual coefficient")
    upper = (base + 2 * sum(abs(z) for z in coeffs[1:])) / (-coeffs[0])
    check(0 < v[0] <= upper < 1 and upper - v[0] < Q(1, 10**7), "wide or invalid enclosure")
    check_visibility(plane, v[0], upper)
    return v[0], upper


if __name__ == "__main__":
    for name in ("plane", "incompatible"):
        lo, hi = replay(name == "plane")
        print(name, lo, "<=", "visibility", "<=", hi)
