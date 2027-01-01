"""Exact moment equations for the transverse construction.

Each resonant multiplier here is alpha_j * a_j^(1/3). All coefficients
after this choice of variables are rational.
"""
from fractions import Fraction as Q
from math import prod


def solve(r):
    assert r >= 2
    a = {j: 4**(j-1) for j in range(1, r+2)}
    S = sorted([*a.values(), *[9*a[j] for j in range(1, r)]])
    assert len(set(S)) == 2*r and S[:3] == [1, 4, 9]

    def derivative(x):
        return prod(x-y for y in S if y != x)

    def other(j, x, resonance=False):
        return prod(a[l]-x for l in range(1, r+1)
                    if l != j and not (resonance and l == j+1))

    s = (-1)**(r-1)
    y1 = s*Q(15, 4)*other(1, 1)*derivative(1)
    y9 = s*Q(585, 4)*other(1, 9)*derivative(9)
    A = (y9-y1)/8
    B = y1-A
    assert s*A > 0 and 1 < -B/A < 9
    c = {z: (A*z+B)/derivative(z) for z in S}
    sign, weight, tune = {}, {}, {}
    for j in range(1, r):
        b = 9*a[j]
        v = c[b]/(Q(585, 4)*a[j]*other(j, b))
        assert v
        sign[j] = 1 if v > 0 else -1
        weight[j] = abs(v)
    assert weight[1] == 1 and sign[1] == s
    sign[r] = 1
    # The last coefficient is stored as a_r^(1/3) * lambda_r.
    weight[r] = c[a[r+1]]/(42*a[r]*other(r, a[r+1]))
    assert weight[r] > 0
    base = {a[j]: Q(15, 4)*sign[j]*weight[j]*a[j]*other(j, a[j])
            for j in range(1, r)}
    for j in range(1, r):
        z = a[j+1]
        tune[j] = (c[z]-base.get(z, 0))/(42*weight[j]*a[j]*other(j, z, True))

    # Reassemble all coefficients directly before testing the moments.
    out = {z: Q(0) for z in S}
    for j in range(1, r):
        z = a[j+1]
        out[z] += 42*weight[j]*a[j]*tune[j]*other(j, z, True)
        out[a[j]] += base[a[j]]
        z = 9*a[j]
        out[z] += Q(585, 4)*sign[j]*weight[j]*a[j]*other(j, z)
    z = a[r+1]
    out[z] += 42*weight[r]*a[r]*other(r, z)
    assert c == out
    values = [sum(b*z**m for z, b in out.items()) for m in range(2*r-1)]
    assert all(x == 0 for x in values[:-1]) and values[-1] == A
    return sign, weight, tune, A


def checks():
    for r in range(2, 19):
        sign, w, u, A = solve(r)
        print("N=%2d  eliminated=%2d  first change at order %3d  sign=%+d" %
              (r+2, 2*r-2, 6*r, (A > 0)-(A < 0)))
    print("PASS rational signed weights, doubled frequencies and moment ranks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    checks()
