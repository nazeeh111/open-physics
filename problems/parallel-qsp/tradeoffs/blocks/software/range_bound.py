"""Certified range of the beta-window Schur score, q >= 9.

Use Python 3.10+ and supply K Q N as positional integer arguments, where
N is the actual block length. The exact short list applies through qL/3.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb

from collective import enclosure


@dataclass(frozen=True)
class Report:
    scalar: Q
    lower: Q
    upper: Q
    witness: tuple[int, int] | None


def comparison(k: int, q: int, n: int, max_terms: int = 100_000) -> Report:
    """Evaluate A_n and give a certified interval for B_n. Inputs are integers."""
    if any(type(z) is not int for z in (k, q, n, max_terms)):
        raise ValueError("all arguments must be integers")
    if k < 2 or k % 2 or q < 9 or n < k * (2 * q + 1):
        raise ValueError("need positive even k, q >= 9, n >= k(2q+1)")
    L = k * (2 * q - 1)
    h = n - L - 2 * k
    if h + k + 1 > max_terms:
        raise ValueError("increase max_terms for this many coefficients")
    scale = Q(q**q, (q - 1) ** (q - 1)) ** k
    prev, c = 0, 2**k
    last = comb(n, k - 1)
    scalar = peak = Q(0)
    witness = None
    for t in range(h + k + 1):
        i = k + t
        count = last * (n - i + 1) // i
        scalar = max(scalar, Q(c, count))
        if 3 * n <= q * L and q * i < 3 * n:
            y = Q(abs(c - prev), count - last)
            if y > peak:
                peak, witness = y, (n - i, i)
        # Differentiate (2+z)^k(1+z)^h and clear (2+z)(1+z).
        a = (k + 2 * h - 3 * t) * c + (h + k - t + 1) * prev
        nxt, r = divmod(a, 2 * (t + 1))
        if r or nxt < 0:
            raise ArithmeticError("invalid generating-function recurrence")
        last, prev, c = count, c, nxt
    if c or prev != 1:
        raise ArithmeticError("degree or leading coefficient mismatch")
    # For the short list the score can also use the first zero after the
    # support. This index cannot win: |z_i| <= A_n whenever c_i = 0.
    small = min(k, 4 * q - 2)
    excess = Q(small, (2 * q - 1) * small + 1)
    if witness is not None:
        if not scalar <= peak <= (1 + excess) * scalar:
            raise ArithmeticError("range comparison failed")
        return Report(scale * scalar, scale * peak, scale * peak, witness)
    upper = 1 + min(excess, Q(k, n - 2 * k + 1) + Q(1, q**4))
    return Report(scale * scalar, scale * scalar, scale * scalar * upper, None)


def number(s):
    if not s.isascii() or not s.isdecimal():
        raise ValueError("use ordinary unsigned decimal integers")
    return int(s)


def main():
    ap = ArgumentParser(description=__doc__, allow_abbrev=False)
    ap.add_argument("k", type=number)
    ap.add_argument("q", type=number)
    ap.add_argument("n", type=number)
    a = ap.parse_args()
    try:
        result = comparison(a.k, a.q, a.n)
        print("A_n in", *enclosure(result.scalar, 14))
        print("B_n in", enclosure(result.lower, 14)[0], enclosure(result.upper, 14)[1])
        if result.witness:
            print("Exact maximum at", result.witness)
        else:
            print("General comparison bounds. Exact two-row formula unavailable at this n.")
    except ValueError as e:
        ap.error(str(e))


if __name__ == "__main__":
    main()
