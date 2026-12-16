#!/usr/bin/env python3
"""Exact algebra controls for the Wilson orbit-heat derivative proof.

One test fills lattice loops by sorted swaps with random noncommuting unit
quaternions on links, comparing the first-order edge sum to the oriented
abelian filling. The other verifies the scalar integration-by-parts
identities on a periodic ring by integrating polynomial coefficients.
"""
from collections import Counter
from fractions import Fraction
from random import Random

ONE = (1, 0, 0, 0)
UNITS = [tuple(s*int(i == j) for i in range(4))
         for s in (-1, 1) for j in range(4)]


def mul(a, b):
    r, x, y, z = a
    s, u, v, w = b
    return (r*s-x*u-y*v-z*w, r*u+s*x+y*w-z*v,
            r*v+s*y+z*u-x*w, r*w+s*z+x*v-y*u)


def inv(a):
    w, x, y, z = a
    return (w, -x, -y, -z)


def shift(x, step):
    return tuple(a+(1 if step > 0 else -1)*int(abs(step) == i+1)
                 for i, a in enumerate(x))


def loop_controls(stats):
    rng = Random(72)
    fields = {}

    def path(base, steps):
        product, linear = ONE, 0
        x = base
        for j in steps:
            end = shift(x, j)
            key = (x if j > 0 else end, abs(j))
            if key not in fields:
                fields[key] = (rng.choice(UNITS), rng.randrange(-9, 10))
            u, val = fields[key]
            product = mul(product, u if j > 0 else inv(u))
            linear += val if j > 0 else -val
            x = end
        return product, linear, x

    root = (0, 0, 0, 0)
    for size in range(2, 9):
        for _ in range(14):
            a = [rng.randrange(1, 5) for _ in range(size)]
            steps = a + [-j for j in a]
            rng.shuffle(steps)
            original, linear, final = path(root, steps)
            assert final == root
            total, value = ONE, 0
            swaps = 0
            for end in range(len(steps), 1, -1):
                for i in range(end-1):
                    j, k = steps[i:i+2]
                    if abs(j) <= abs(k):
                        continue
                    prefix, _, at = path(root, steps[:i])
                    face, delta, back = path(at, [j, k, -j, -k])
                    assert at == back
                    total = mul(total, mul(mul(prefix, face), inv(prefix)))
                    value += delta
                    steps[i:i+2] = k, j
                    swaps += 1
            sorted_product, sorted_linear, final = path(root, steps)
            assert final == root and sorted_product == ONE and sorted_linear == 0
            assert swaps <= len(steps)**2//2
            assert total == original and value == linear
            stats["swaps"] += swaps
            stats["filled loops"] += 1
            stats["orientation detections"] += linear != -linear


def polynomial_controls(stats):
    # The scalar model uses D=d/dx, q(x)=Z^{-1}(1+a*x^2*(1-x)^2)^4.
    # Test integrals of S^2, S^4 and the twice-differentiated density.
    def convolution(x, y):
        out = [0]*(len(x)+len(y)-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                out[i+j] += a*b
        return out

    def power(x, n):
        result = [1]
        for _ in range(n):
            result = convolution(result, x)
        return result

    def derivative(x):
        return [i*a for i, a in enumerate(x) if i]

    def integral(*args):
        p = [1]
        for x in args:
            p = convolution(p, x)
        return sum(Fraction(a, i+1) for i, a in enumerate(p))

    test = [0, 0, 1, -2, 1]
    for a in range(1, 30):
        f = [1, 0, a, -2*a, a]
        p = power(f, 4)
        fp = derivative(f)
        fpp = derivative(fp)
        # S=4f'/f and DS=4(f''/f-f'^2/f^2).
        assert 16*integral(f, f, fp, fp) == -4*(integral(f, f, f, fpp)-integral(f, f, fp, fp))
        assert 256*integral(power(fp, 4)) == -192*(integral(fp, fp, fpp, f)-integral(power(fp, 4)))
        lhs = integral(test, derivative(derivative(p)))
        rhs = integral(derivative(derivative(test)), p)
        assert lhs == rhs and lhs != 0
        stats["integration identities"] += 3


if __name__ == "__main__":
    totals = Counter()
    loop_controls(totals)
    polynomial_controls(totals)
    print(sorted(totals.items()))
