"""A second, tighter mixed certificate. Parallel words may have arbitrary degree."""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb

from comb_bound import X, Y
from verify import integer, require


def split_low(signed, b):
    """Move the low singletons and the empty word to the serial polynomial."""
    odd = defaultdict(int)
    high = {}
    for word, v in signed.items():
        if sum(word) >= b // 2:
            high[word] = v
        elif not word:
            odd[(1,)] += v
        else:
            (j,) = word
            require(v % 4 == 0, "serial quarter")
            # x W_j = T_1/2 + (T_{2j-1}+T_{2j+1})/4.
            odd[1,] += v // 2
            odd[2 * j - 1,] += v // 4
            odd[2 * j + 1,] += v // 4
    return {k: v for k, v in odd.items() if v}, high


def power_basis(odd, b):
    last, now = [0, 1], [1]  # T_{-1}=T_1
    out = [0] * b
    for j in range(b):
        u = odd.get((j,), 0)
        for i, x in enumerate(now):
            out[i] += u * x
        nxt = [0] + [2 * x for x in now]
        for i, x in enumerate(last):
            nxt[i] -= x
        last, now = now, nxt
    return out


def halve(poly, side, pascal):
    # Numerators of 2^d P((t+side)/2), d=b-1, on [-1,1].
    q = [0] * len(poly)
    for j, row in enumerate(pascal):
        a = poly[j] << (len(poly) - 1 - j)
        for k, v in enumerate(row):
            q[k] += (-a if side < 0 and (j - k) % 2 else a) * v
    return q


def cover(odd, b, cap):
    """Prove |q|<=cap in the numerator units, using odd symmetry."""
    pascal = [[comb(j, k) for k in range(j + 1)] for j in range(b)]
    todo = [(halve(power_basis(odd, b), 1, pascal), cap.numerator << (b - 1))]
    count = 0
    while todo:
        count += 1
        require(count <= 4000, "serial subdivision limit")
        v, u = todo.pop()
        if sum(map(abs, v)) * cap.denominator <= u:
            continue
        require(abs(v[0]) * cap.denominator <= u, "serial bound below a value")
        for side in (-1, 1):
            todo.append((halve(v, side, pascal), u << (b - 1)))
    return count


def witness(b, d, Z, x):
    """Value of a dual functional on xR. d[j]/Z is its R Laurent coefficient."""
    require(0 <= x <= 1, "dual point")
    rate = 2 * x * x - 1
    t, u = Q(1), rate
    result = x * d[0]
    for j in range(1, len(d)):
        multiplier = x * u
        if b // 2 <= j < b:
            multiplier += -2 * (1 + x * u) if j % 2 else 2 - x * (1 + u)
        result += 2 * d[j] * multiplier
        t, u = u, 2 * rate * u - t
    return result / Z


def certify(record, signed, b, d, Z):
    require(type(record) is list and len(record) == 2, "tightening inputs")
    point, ceiling = map(integer, record)
    odd, high = split_low(signed, b)
    require(0 < point < X and ceiling > 0, "bad tightening")
    qnorm = Q(ceiling, Y)
    boxes = cover(odd, b, Z * qnorm)
    low = witness(b, d, Z, Q(point, X))
    return odd, high, qnorm, low, boxes
