"""Independent coefficient and packing checks for the positive remainder.

For a caller-supplied table, check all nonnegative coefficients, all
capacities and the full polynomial identity. No elimination recurrence,
dual, stationary point test or LP implementation is used in this check.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from math import comb

from verify import integer, require


def cheb_terms(n):
    """Closed formula for T_n in the power basis."""
    if not n:
        return [(0, 1)]
    result = []
    for j in range(n // 2 + 1):
        c, r = divmod(n * (-1) ** j * comb(n - j, j) * 2 ** (n - 2 * j), 2 * (n - j))
        require(r == 0, "nonintegral coefficient")
        result.append((n - 2 * j, c))
    return result


def feasible(q, i, a, extra):
    """Place at most two special letters. Units of sizes 1 and 2 follow."""
    for mask in range(1 << len(extra)):
        used = sum(x for j, x in enumerate(extra) if mask >> j & 1)
        l, r = q - used, q - sum(extra) + used
        if min(l, r) >= 0 and l + r >= 2 * i + a and l // 2 + r // 2 >= i:
            return True
    return False


def check(p, data, d):
    require(integer(p, 7) % 2 == 1 and integer(d, 1) > 0, "input")
    q = p // 2
    coefficients = [0] * (p + 1)
    harmonics = defaultdict(int)
    for (i, a, extra), v in data.items():
        integer(i, 0)
        integer(a, 0)
        integer(v, 1)
        require(
            len(extra) <= 2 and all(integer(t, 1) for t in extra), "invalid letters"
        )
        require(feasible(q, i, a, extra), "does not fit the cap")
        if not extra:
            for k in range(a + 1):
                coefficients[2 * i + k] += 8 * v * comb(a, k)
            continue
        require(a == 0, "unexpected mixed term")
        # Convert the squared letters to cosines. All entries scaled by 8.
        if len(extra) == 1:
            t = extra[0]
            harmonics[i, 0] += 4 * v
            harmonics[i, t] += 4 * v
        else:
            j, k = extra
            for t in (0, 0, j, j, k, k, j + k, abs(k - j)):
                harmonics[i, t] += v
    table = [cheb_terms(n) for n in range(p + 1)]
    for (i, n), v in harmonics.items():
        for j, c in table[n]:
            coefficients[2 * i + j] += c * v
    # Restore the monic contribution and the normalized affine correction.
    scale = 4**q
    b = p * (scale - (-1) ** q)
    e = (p - 1) * scale
    target = [8 * d * (e * comb(p, j) - b * comb(p - 1, j)) for j in range(p + 1)]
    target[0] += 8 * d * (b - e)
    for j, c in table[p]:
        target[j] -= 8 * d * (p - 1) * c
    require(target == [c * e for c in coefficients], "power identity does not hold")
    negative_mass = Q(b - e + 7 * (p - 1), e * 2**p)
    require(b - e > p - 1, "constant sign")
    return 1 + 2 * negative_mass


def validate_terminal(data, d):
    """A separate reconstruction of the constant-size terminal identity."""
    integer(d, 1)
    k = 50
    n = 2 * k + 1
    left = [0] * (n + 1)
    for (i, a), v in data.items():
        require(
            0 <= integer(i) < k and integer(a, 0) + 2 * i < n and integer(v) > 0,
            "terminal word",
        )
        for j in range(a + 1):
            left[2 * i + j] += v * comb(a, j)
    # Evaluate both sides at 102 integers instead of following elimination.
    for y in range(-51, 51):
        x = 1 + y
        values = [1, y]
        while len(values) <= n:
            values.append(2 * y * values[-1] - values[-2])
        h = sum((j + 1) * (1 + values[n - 2 * j]) for j in range(0, k + 1, 2))
        rhs = Q(x, 4) + sum(x**a for a in range(2, n + 1)) - Q(h, 4**k)
        rhs -= Q((x + x * x) * sum(y ** (2 * i) for i in range(26)), 1000)
        require(sum(c * y**i for i, c in enumerate(left)) == d * rhs, "terminal value")


def exceptional():
    """All half-unit words used in the order-independent p=5 argument."""

    # The seven-term primal at m=2, in the ordinary power basis.
    # Substitution x=T_(m/2) preserves the identity and scales both bins.
    from algebra import power
    from basis_check import identity
    from cases import cheb

    primal = [
        ((), -17),
        ((2, 2), 80),
        ((2, 2, 2, 2), 1040),
        ((2, 2, 4), 920),
        ((4, 4), 25),
        ((5,), -32),
        ((5, 5), 32),
    ]
    _, cost, cap = identity(power(cheb(2), 10), 2, [(w, Q(v, 2048)) for w, v in primal])
    require(cost == Q(1073, 1024) and cap == 5, "exceptional upper bound")

    # Z at integer coordinates twice the index in units m/2, multiplied by 8.
    def score(j):
        return {0: 0, 4: 14, 8: 8, 10: 0, 12: -2, 16: 32, 20: 64}.get(abs(j), 1)

    n = 0
    stack = [(1, 0, 1, {0: 1})]
    while stack:
        least, total, mask, weights = stack.pop()
        if not any(mask & (1 << k) for k in range(max(0, total - 10), 11)):
            continue
        top = sum(score(j) * c for j, c in weights.items())
        require(0 <= top <= 8 * sum(weights.values()), "exceptional dual")
        n += 1
        for a in range(least, min(10, 20 - total) + 1):
            step = defaultdict(int)
            for j, c in weights.items():
                step[j - a] += c
                step[j] += 2 * c
                step[j + a] += c
            stack.append((a, total + a, mask | (mask << a), step))
    require(n == 2361, "half-unit word count")
    # 2*Z - evaluation at 1 on T_m^10. In these coordinates m is four.
    mass = sum(comb(10, i) * score(4 * (i - 5)) for i in range(11))
    require(2 * Q(mass, 8 * 2**10) - 1 == Q(1073, 1024), "exceptional price")
    return n


def validate_words(p, data, d, stream):
    """At order two, check each emitted pair against the proved identity."""
    from collections import Counter

    q = p // 2
    step = 2**p
    # Four terms restore the signed top and the affine correction.
    e = Q(2, step)
    c = Q(p, p - 1) * (1 - (-1) ** q * e)
    expected = (
        ((2,) * q, (2,) * q, c / 2),
        ((), (), (1 - c + e) / step),
        ((p,), (), -8 * e / step),
        ((p,), (p,), 8 * e / step),
    )
    stream = iter(stream)
    for row in expected:
        require(next(stream, None) == row, "signed affine terms")
    for ((i, a, w), n), (left, right, coef) in zip(data.items(), stream, strict=True):
        required = Counter(2 * t for t in w)
        required[2] += a
        required[4] += i
        require(
            Counter(left + right) == required and max(sum(left), sum(right)) <= p,
            "emitted terms or packing",
        )
        require(coef * d * step == n * 2**a, "emitted coefficient")


def replay(powers):
    from power_exact import emit, expansion, price, terminal

    print("Half-unit words checked:", exceptional())
    validate_terminal(*terminal())
    print("102 terminal evaluations passed", flush=True)
    for p in powers:
        data, d = expansion(p)
        result = check(p, data, d)
        validate_words(p, data, d, emit(2, p, data, d))
        require(result == price(p), "incorrect signed amplitude")
        print(p, len(data), d.bit_length(), "coefficients and lists OK", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", nargs="*", type=int)
    replay(parser.parse_args().p or [*range(7, 401, 2), 401, 403])
