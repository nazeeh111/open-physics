"""Finite diagnostics for curvature averages and Wilson thermal estimates.

All computations use exact arithmetic. The inputs are fixed arrays or
pseudorandom rational data with a published seed. The tests do not check
analytic estimates, volume limits or the existence of a mass gap.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod
from random import Random

SEED = 614027
rng = Random(SEED)


def qmul(a, b):
    """The group of signed quaternion units, encoded by ±1, ±2, ±3, ±4."""
    sg = 1 if a * b > 0 else -1
    i = abs(a)
    j = abs(b)
    table = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))
    return sg * table[i-1][j-1]


def qinv(a):
    return a if abs(a) == 1 else -a


def qprod(*terms):
    t = 1
    for x in terms:
        t = qmul(t, x)
    return t


def tree_check(side):
    sites = list(product(*(range(d) for d in side)))
    def shift(x, i, s=1):
        return x[:i] + ((x[i]+s) % side[i],) + x[i+1:]
    tree = {(x, i) for x in sites for i in range(4)
            if not any(x[i+1:]) and x[i] < side[i]-1}
    assert len(tree) == len(sites)-1
    centers = {(x, i): 1 if (x, i) in tree else rng.choice((-4, -3, -2, -1, 1, 2, 3, 4))
               for x in sites for i in range(4)}
    recon = {e: 1 for e in tree}
    free, wrong = 0, 0
    def reconstruct(x, i, j):
        k = shift(x, j, -1)
        # Flux along +i, +j, -i, -j from k. The third factor
        # is the inverse of the edge to be reconstructed.
        a, b, c = (k, i), (shift(k, i), j), (k, j)
        y = qprod(centers[a], centers[b], qinv(centers[x, i]), qinv(centers[c]))
        t = qprod(qinv(recon[c]), qinv(y), recon[a], recon[b])
        assert (x, i) not in recon and t == centers[x, i]
        recon[x, i] = t
        return qprod(qinv(recon[c]), qinv(y), recon[b], recon[a]) != t
    for i in reversed(range(4)):
        for x in sorted(sites, key=lambda y: sum(y[i+1:])):
            if x[i] == side[i]-1 or (x, i) in tree:
                continue
            j = next(z for z in range(i+1, 4) if x[z])
            wrong += reconstruct(x, i, j)
    for i in range(4):
        for x in sorted(sites, key=sum):
            if x[i] != side[i]-1:
                continue
            if sum(x) == x[i]:
                free += 1
                recon[x, i] = centers[x, i]
                continue
            j = next(z for z in range(4) if z != i and x[z])
            wrong += reconstruct(x, i, j)
    assert recon == centers and free == 4 and wrong > 0
    return len(centers), len(centers)-4-len(tree), wrong


def multiply(a, b):
    # Bidegrees in delta and s, truncated modulo (delta^2,s^3).
    z = {}
    for (d, n, q), c in a.items():
        for (e, k, r), t in b.items():
            if d+e > 1 or n+k > 2:
                continue
            u = qmul(q, r)
            key = (d+e, n+k, abs(u))
            z[key] = z.get(key, Q(0)) + c*t*(1 if u > 0 else -1)
    return {k: x for k, x in z.items() if x}


def qexp(a):
    result = {(0, 0, 1): Q(1)}
    power = result.copy()
    for n in (1, 2, 3):
        power = multiply(power, a)
        for k, t in power.items():
            result[k] = result.get(k, Q(0)) + t/factorial(n)
    return {k: x for k, x in result.items() if x}


def obstruction():
    # Wilson cost in the defining SU(2) representation is
    # 1 minus the real part of the unit quaternion product.
    for sign in (-1, 1):
        for a in (-2, 1, 4):
            for b in (-3, 1, 5):
                t = {(0, 0, 1): Q(1)}
                for j, (axis, coeff) in enumerate(((2, -a), (3, -b), (2, a), (3, b))):
                    u = {(0, 1, axis): Q(coeff)}
                    if j == 0:
                        u[1, 0, 4] = Q(sign)
                    t = multiply(t, qexp(u))
                assert (0, 2, 1) not in t
                assert -2*t[1, 2, 1] == 4*sign*a*b
                assert t[0, 2, 4] == 2*a*b
    return 18


def tile_test(side):
    # Verify the mean-plus-differences identity on the exact integer
    # subdivision, including the last generation of unequal side lengths.
    grid = list(product(*(range(n) for n in side)))
    f = {x: rng.randrange(-19, 20) for x in grid}
    uv = {x: rng.randrange(-7, 8) * rng.randrange(-13, 14) for x in grid}
    def mean(arr, pts):
        return Q(sum(arr[p] for p in pts), len(pts))
    def cost(box, pts):
        if len(pts) == 1:
            return Q(0), 0
        mx, my = mean(f, pts), mean(uv, pts)
        children = {}
        for x in pts:
            key = tuple((lo, hi) if hi-lo == 1 else (
                (lo, (lo+hi)//2) if i < (lo+hi)//2 else ((lo+hi)//2, hi))
                for (lo, hi), i in zip(box, x))
            children.setdefault(key, []).append(x)
        assert 1 < len(children) <= 2**len(side)
        edge = sum(abs(uv[x[:j]+(x[j]+1,)+x[j+1:]]-uv[x])
                   for x in pts for j in range(len(side)) if x[j]+1 < box[j][1])
        assert sum(abs(uv[x]-my) for x in pts) <= max(b-a for a, b in box)*edge
        val, ct = Q(0), 1
        for b, sub in children.items():
            val += (mean(f, sub)-mx)*sum(uv[x]-my for x in sub)
            delta, n = cost(b, sub)
            val += delta
            ct += n
        return val, ct
    val, ct = cost(tuple((0, n) for n in side), grid)
    assert mean(f, grid)*sum(uv.values()) + val == sum(f[x]*uv[x] for x in grid)
    return ct


def main():
    sides = ((3, 4, 5, 6), (7, 5, 4, 3), (3, 3, 3, 3))
    tests = [tree_check(s) for s in sides]
    print("Quaternion tree cases (edges, reconstructed, wrong-order detections)", tests)
    print("SU(2) mixed cubic Hessian controls", obstruction())
    print("Non-singleton tiles",
          [tile_test(s) for s in ((8, 9), (9, 10, 13), (15, 14), (15, 8, 9))])


if __name__ == "__main__":
    main()
