"""First exact Chebyshev tolerance and optimum on its initial interval."""

from argparse import ArgumentParser
from fractions import Fraction as Q

from threshold import require, tolerance


def jet(m):
    """Power coefficients of T_m(1+2z)."""
    p = [1]
    for l in range(m):
        c, rem = divmod(2 * (m*m-l*l) * p[-1], (l+1) * (2*l+1))
        require(not rem, "Chebyshev recurrence")
        p.append(c)
    return p


def first(k, s):
    """Return first breakpoint and coefficient arrays in the proof."""
    require(type(k) is int and 1 <= k <= 8192, "use 1 to 8192 basic slots")
    require(type(s) is int and 1 <= s <= 256, "use 1 to 256 spare slots")
    x, y = jet(k) + [0] * s, jet(k + s)
    mass = [j * v for j, v in enumerate(y)]
    total, prefix = sum(mass), 0
    for j, z in enumerate(mass):
        prefix += z
        if 2 * prefix >= total:
            return Q(x[j], 2 * y[j]), j, x, y
    raise ValueError("missing median")


def exact(k, s, delta):
    """Return the optimal absolute weight or reject outside the first branch."""
    delta = tolerance(delta)
    d, _, x, y = first(k, s)
    require(delta <= d, "outside the initial interval")
    x[0] += (-1)**k
    p, q = delta.numerator, delta.denominator
    return Q(sum(abs(q * a - 2 * p * b) for a, b in zip(x, y)), 2*q)


def binary(n):
    """Unambiguous exact output even when the decimal has thousands of digits."""
    return f"{n.numerator:#x}/{n.denominator:#x}"


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("k", type=int)
    p.add_argument("spares", type=int)
    p.add_argument("--error")
    args = p.parse_args()
    d, i, _, _ = first(args.k, args.spares)
    print("Median", i)
    print("First breakpoint", d if d.denominator.bit_length() < 3000 else binary(d))
    if args.error is not None:
        result = exact(args.k, args.spares, args.error)
        print("Exact optimum", result if result.numerator.bit_length() < 3000 else binary(result))


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
