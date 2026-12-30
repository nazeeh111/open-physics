"""Independent binary check using every two-row score from collective.py.

Run beside collective.py and variance_check.py with python3 -BSO variance_test.py.
This test uses neither coefficient truncation nor the derivative sign count.
"""

from fractions import Fraction as Q
from math import comb, perm

from collective import Block, beta
from variance_check import G_HI, G_LO, V_HI, V_LO, N, require


def numerator_scores(block):
    factor = perm(block.n, block.window.degree) / block.window.scale
    for r in range(block.n // 2 + 1):
        shape = (block.n - r, r) if r else (block.n,)
        val = factor * block.score(shape)
        require(val.denominator == 1, ("score unit", r))
        yield val.numerator


def evaluate(block, nums, v):
    """Differentiate s_(n-r,r)(1-v,v) by its two-variable alternant."""
    n = block.n
    a, b = v.denominator - v.numerator, v.numerator
    w = a + b
    left, right = a ** (n + 1), b ** (n + 1)
    first = second = change = total = 0
    for r, u in enumerate(nums):
        dim = comb(n, r) - (comb(n, r - 1) if r else 0)
        diff = left - right
        shifted = left * (r * a - (n - r + 1) * b) - right * ((n - r + 1) * a - r * b)
        mass = dim * diff
        total += mass
        first += mass * u
        second += mass * (u * u)
        change += dim * shifted * (u * u)
        left = left // a * b
        right = right // b * a
    require(total == (a - b) * w**n, "Schur mass")
    unit = block.window.scale / perm(n, block.window.degree)
    target, risk = block.window.trace_and_risk([1 - v, v])
    require(unit * first == target * total, "first moment")
    value = unit**2 * Q(second, total)
    derivative = (
        unit**2 * w * (change * (a - b) + 2 * a * b * second) / (total * a * b * (a - b))
    )

    # Product rule on the binary trace with variable v.
    slope = Q(0)
    f = block.window
    for x, sign in ((v, 1), (1 - v, -1)):
        slope += sign * f.scale * sum(j * d * x ** (j - 1) for j, d in f.coefficients().items())
    require(v * (1 - v) * slope**2 == risk, "slope")
    return n * (value - target**2), n * (derivative - 2 * target * slope)


def main():
    block = Block(beta(4, 16), N)
    nums = tuple(numerator_scores(block))
    require(len(nums) == 601, "all two-row scores")
    for v, sign in ((V_LO, 1), (V_HI, -1)):
        value, derivative = evaluate(block, nums, v)
        require(G_LO < value < G_HI, "variance bracket")
        require(sign * derivative > 0, "derivative sign")
    print("All 601 binary scores give the certified variance bracket at both endpoints.")
    print("Direct derivatives are positive on the left and negative on the right.")


if __name__ == "__main__":
    main()
