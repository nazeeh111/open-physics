"""Secant vectors in the stereographic chart, integer Bernstein controls."""

from functools import lru_cache
from math import comb, lcm


def require(v, w):
    if not v:
        raise ArithmeticError(w)


def controls(poly):
    # divide the antisymmetric numerator by t-u.
    a = poly + [0] * (23 - len(poly))
    b = [(0 if i % 2 else comb(11, i // 2)) for i in range(23)]
    s = [[a[i] * b[j] - a[j] * b[i] for j in range(23)] for i in range(23)]
    out = [[0] * 22 for i in range(22)]
    for i in reversed(range(1, 23)):
        out[i - 1] = s[i][:-1]
        require(s[i][-1] == 0, "division")
        for j, x in enumerate(out[i - 1]):
            s[i - 1][j + 1] += x
    require(not any(s[0]), "division residue")
    return out


@lru_cache(None)
def forms():
    t = [0] * 22
    for i in range(11):
        t[2 * i] = comb(10, i)
    u = [0] + t[:-1]
    row = [[2 * (x * y - z * w) for y, w in zip(t, u)] for x, z in zip(t, u)]
    ans = [row]
    # odd powers of z then radius times even powers of z
    for style in (0, 1):
        for k in range(6):
            p = 1 + 2 * k - style
            y = [0] * 23
            for i in range(11 - p - style + 1):
                a = comb(11 - p - style, i) * (2**p)
                y[p + 2 * i] += a
                if style:
                    y[p + 2 * i + 2] -= a
            ans.append(controls(y))
    return ans


@lru_cache(None)
def trans(a, b, base):
    n = 21
    # coefficient of x^j in ((a+(b-a)x)/base)^i changed to degree n Bernstein form
    D = lcm(*(comb(n, i) for i in range(n + 1)))
    return [
        [
            sum(
                (
                    comb(i, j)
                    * a ** (i - j)
                    * (b - a) ** j
                    * comb(k, j)
                    * (D // comb(n, j))
                )
                for j in range(min(i, k) + 1)
            )
            * base ** (n - i)
            for i in range(n + 1)
        ]
        for k in range(n + 1)
    ]


def apply(A, B):
    return [[sum(a * b for a, b in zip(x, y, strict=True)) for y in B] for x in A]


def vertices(U=80, V=1000, parts=4):
    # 0<=t<=1 and -U/V<=u<=U/V
    N = trans(-U, U, V)
    P = [apply(N, A) for A in forms()]
    for i in range(parts):
        T = trans(i, i + 1, parts)
        c = [apply(T, A) for A in P]
        for h in range(22):
            for j in range(22):
                line = [w[h][j] for w in c]
                require(line[0] > 0, "secant mass")
                yield line
