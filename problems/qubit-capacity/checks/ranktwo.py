#!/usr/bin/env python3
"""Exact bounds and two small grouping-channel checks for paper/ranktwo.tex.

All comparisons use integers or rational intervals. No numerical linear algebra
or external packages are needed. Run with python3 -B checks/ranktwo.py.
"""

from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, isqrt


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Natural logarithms. Reduce the argument to [1,2], then sum the atanh
# series. A geometric series bounds the omitted positive tail.
def series(t):
    z = (t - 1) / (t + 1)
    check(0 <= z <= F(1, 3), "logarithm reduction")
    lower = 2 * sum(z**i / i for i in range(1, 81, 2))
    return lower, lower + 2 * z**81 / (81 * (1 - z*z))


LOG_TWO = series(F(2))


def log_bounds(t):
    check(t > 0, "logarithm domain")
    if t < 1:
        lo, hi = log_bounds(1/t)
        return -hi, -lo
    k = 0
    while t >= 2:
        t /= 2
        k += 1
    a, b = series(t)
    return a + k*LOG_TWO[0], b + k*LOG_TWO[1]


def entropy(x):
    """Binary entropy in nats, with rational x strictly between 0 and 1."""
    a, b = log_bounds(1/x)
    c, d = log_bounds(1/(1-x))
    return (x*a + (1-x)*c, x*b + (1-x)*d)


def bits(pair):
    lo, hi = pair
    check(lo >= 0, "nonnegative entropy")
    return lo / LOG_TWO[1], hi / LOG_TWO[0]


def sqrt_bounds(x):
    scale = 10**30
    k = isqrt(x.numerator * scale**2 // x.denominator)
    return F(k, scale), F(k+1, scale)


def g(x, overlap):
    """Entropy of the two eigenvalues and its x derivative, both in nats."""
    a = 1-overlap**2
    lo, hi = sqrt_bounds(1-4*a*x*(1-x))
    check(0 < lo <= hi < 1 and 0 < x <= F(1, 2), "mixture range")
    values = (entropy((1-hi)/2)[0], entropy((1-lo)/2)[1])
    slopes = (a*(1-2*x)*log_bounds((1+lo)/(1-lo))[0]/hi,
              a*(1-2*x)*log_bounds((1+hi)/(1-hi))[1]/lo)
    return values, slopes


def difference(plus, minus, c, d):
    return c*plus[0] - d*minus[1], c*plus[1] - d*minus[0]


def bounds():
    p = F(25127, 30000)
    c = (F(20254, 25127))**2
    x = F(1, 10000)
    w = F("0.8375586")
    check(p - (1-p)/20255 > w, "minimum first-row weight")
    check((2*p-1)**4 > 2*p**3*(1-p), "positive small-bias coefficient")
    h_upper = F("0.00147303353")
    b_lower = F("0.00147303352")
    e_upper = F("0.00089686226")
    check(bits(entropy(x))[1] < h_upper, "h upper bound")
    check(bits(g(x, F(1, 20254))[0])[0] > b_lower, "receiver lower bound")
    check(bits(g(x, c)[0])[1] < e_upper, "environment upper bound")
    gain = (w*w+(1-w)**2)*b_lower - w*w*e_upper - (1-w*w)*h_upper
    check(gain > F("0.0000033619"), "biased gain")
    check(gain/2 - F(1, 10**13) > F("0.00000168"), "projector gain")
    print("Uniform biased lower bound (bits) =", gain)

    # On the scale n=60000j, bound the ranks with the hook formula and
    # multinomial type estimate. At j=1 logarithmic losses are largest per site.
    n = 60000
    q = F(4873, 20000)
    check(bits(entropy(1-p))[1] < F(65, 100), "two-half output rank")
    H = (entropy(q)[0] + q*log_bounds(F(3))[0]) / LOG_TWO[1]
    check(H > 1 and 2**(n//100) > (n+3)**10, "channel dimensions")
    check(8 < 2**(n//100), "flag probability")
    check(16*n*10**13 < 2**(n*33//200), "flag entropy loss")

    def threshold(q):
        p = 1 - 2*q/3
        return (2*p-1)**4 - 2*p**3*(1-p)

    check(threshold(F("0.25247103")) > 0 > threshold(F("0.25247104")),
          "threshold bracket")

    # For x <= 1/2 write F(x) for the limiting unflagged gain. The limiting
    # projector gain is F(x)/(2(1-x)). Check the sign of its derivative.
    def limit(x):
        values, slopes = g(x, c)
        w1, w2 = p*p-2*p*(1-p), p*p
        gain = difference(entropy(x), values, w1, w2)
        derivative = difference(log_bounds((1-x)/x), slopes, w1, w2)
        return gain, tuple(v+(1-x)*d for v,d in zip(gain, derivative))

    left = F("0.00009813")
    right = F("0.00009815")
    check(limit(F(1, 2))[0][1] < 0, "symmetric mixture sign")
    check(limit(left)[1][0] > 0 > limit(right)[1][1], "optimizer bracket")
    # F is increasing on [left, x_opt] only up to its own maximum. Bound
    # the projector value from above by integrating the derivative instead.
    lower, upper = bits(limit(left)[0])
    max_slope = limit(left)[1][1] / (2*(1-right)**2*LOG_TWO[0])
    check(F("0.0000016933") < lower/(2*(1-left)), "optimum lower bound")
    check(upper/(2*(1-left)) + (right-left)*max_slope < F("0.0000016934"),
          "optimum upper bound")
    print("Bias and range checks passed.")


def transpose(matrix):
    return list(zip(*matrix))


def multiply(a, b):
    result = []
    for row in a:
        out = [0]*len(b[0])
        for coefficient, other in zip(row, b):
            if coefficient:
                for j, value in enumerate(other):
                    out[j] += coefficient*value
        result.append(out)
    return result


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def check_angles(x, y, entries, multiplicities):
    """Test principal angles directly, without using branching operators."""
    d = sum(multiplicities)
    first, second = (multiply(z, transpose(z)) for z in (x, y))
    scale, rem = divmod(trace(first), d)
    check(scale > 0 and not rem and trace(second) == d*scale, "rank scale")
    for mat in (first, second):
        check(multiply(mat, mat) == [[scale*v for v in row] for row in mat],
              "uniform output")
    product = multiply(first, second)
    power = product
    polynomial = product
    roots = [(scale*value)**2 for value in entries]
    for exponent, root in enumerate(roots, 1):
        expected = sum(count*z**exponent for count,z in zip(multiplicities, roots))
        check(trace(power) == expected, "angle moment")
        # The product of orthogonal projections obeys the polynomial with
        # roots zero and the squared principal cosines.
        tmp = multiply(polynomial, product)
        polynomial = [[root.denominator*v-root.numerator*u for u,v in zip(a,b)]
                      for a,b in zip(polynomial, tmp)]
        if exponent < len(roots):
            power = multiply(power, product)
    check(all(not any(row) for row in polynomial), "angle polynomial")


def small_channel(a):
    """Build both output matrices for one quartet on 2a qubits.

    Up to a common scale and phase L is the antisymmetrized outer product
    of two independent singlet pairings. Use integers in the weight-a basis.
    """
    n = 2*a
    words = [w for w in range(1 << n) if w.bit_count() == a]
    index = {w:i for i,w in enumerate(words)}
    data = []
    for w in words:
        k = (w & ((1 << a)-1)).bit_count()
        data.append((-1)**k * factorial(k) * factorial(a-k))
    flipped = [data[index[w ^ (1 | (1 << a))]] if (w ^ (w >> a)) & 1
               else data[index[w]] for w in words]
    check(a*sum(x*y for x,y in zip(data,flipped)) == -sum(x*x for x in data),
          "two distinct singlets")
    x, y = [], []
    for sites in combinations(range(n), 4):
        columns = [[0]*len(words) for _ in range(2)]
        mask = sum(1 << i for i in sites)
        blocks = {}
        for i, word in enumerate(words):
            a0,b0,c0,d0 = ((word >> j) & 1 for j in sites)
            u, v = (a0-b0)*(c0-d0), (a0-c0)*(b0-d0)
            if u or v:
                blocks.setdefault(word & ~mask, []).append((i,u,v))
        for block in blocks.values():
            for col, vector in zip(columns, (data, flipped)):
                s = sum(u*vector[i] for i,u,v in block)
                t = sum(v*vector[i] for i,u,v in block)
                for i,u,v in block:
                    col[i] = u*t - v*s
        x.append(columns[0])
        y.append(columns[1])
    s = a-2
    m = [(a-2)**2, 2*(a-2), 1]
    check_angles(transpose(x), transpose(y), [F(-1,s), F(1), F(1,s+2)], m)
    check_angles(x, y, [F((s+1)**2-1,a*a), F(-1,a), F(-1)], m)
    print(f"n={n}, r=1: both output ranks and angle spectra passed.")


if __name__ == "__main__":
    bounds()
    for a in (3,4):
        small_channel(a)
