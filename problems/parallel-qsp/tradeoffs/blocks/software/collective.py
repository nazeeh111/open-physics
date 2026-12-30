"""Exact classical postprocessing of a weak Schur outcome and its finite law.

Python 3.10+ standard library. Use rational or integer inputs. See the accompanying README.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Iterable, Iterator
from dataclasses import dataclass, field
from fractions import Fraction as Q
from itertools import pairwise
from math import lcm, perm, prod

Shape = tuple[int, ...]
DEFAULT_BUDGET = 100_000


def _positive(x: int, name: str) -> int:
    if type(x) is not int or x <= 0:
        raise ValueError(f"{name} must be a positive integer")
    return x


def _rational(x: int | Q) -> Q:
    if type(x) not in (int, Q):
        raise ValueError("use an int or Fraction")
    return Q(x)


def _divide(x: int, d: int) -> int:
    q, r = divmod(x, d)
    if r:
        raise ArithmeticError("nonintegral quotient")
    return q


def _shape(n: int, rows: Iterable[int]) -> Shape:
    shape = tuple(_positive(row, "row length") for row in rows)
    if sum(shape) != n or any(a < b for a, b in pairwise(shape)):
        raise ValueError("rows must be weakly decreasing and sum to n")
    return shape


def _spectrum(entries: Iterable[int | Q]) -> tuple[Q, ...]:
    p = tuple(map(_rational, entries))
    if sum(p) != 1 or min(p) < 0:
        raise ValueError("eigenvalues must be nonnegative and sum exactly to one")
    return tuple(x for x in p if x)


@dataclass(frozen=True)
class Window:
    """f(x) = scale * x**a * product(1 - x**s for s in gaps)."""

    a: int
    gaps: tuple[int, ...]
    scale: Q = Q(1)

    def __post_init__(self) -> None:
        _positive(self.a, "a")
        gaps = tuple(_positive(s, "gap") for s in self.gaps)
        if not gaps or sum(gaps) > self.a:
            raise ValueError("supply at least one gap with sum <= a")
        scale = _rational(self.scale)
        if scale <= 0:
            raise ValueError("scale must be positive")
        object.__setattr__(self, "gaps", gaps)
        object.__setattr__(self, "scale", scale)

    @property
    def degree(self) -> int:
        return self.a + sum(self.gaps)

    def coefficients(self) -> dict[int, int]:
        """Integer coefficients BEFORE multiplying by scale."""
        coeff = {self.a: 1}
        for s in self.gaps:
            next_coeff = coeff.copy()
            for j, d in coeff.items():
                next_coeff[j + s] = next_coeff.get(j + s, 0) - d
            coeff = {j: d for j, d in next_coeff.items() if d}
        return coeff

    def _value_slope(self, x: Q) -> tuple[Q, Q]:
        # Product rule independent of coefficients, well-defined even at x = 1.
        value, slope = x**self.a, self.a * x ** (self.a - 1)
        for s in self.gaps:
            v = 1 - x**s
            value, slope = value * v, slope * v - value * s * x ** (s - 1)
        return self.scale * value, self.scale * slope

    def trace_and_risk(self, spectrum: Iterable[int | Q]) -> tuple[Q, Q]:
        """Direct target T and derivative variance V at this state."""
        p = _spectrum(spectrum)
        values, slopes = zip(*(self._value_slope(x) for x in p))
        first = sum(x * g for x, g in zip(p, slopes))
        second = sum(x * g * g for x, g in zip(p, slopes))
        return sum(values), second - first * first


def beta(k: int, q: int) -> Window:
    """Normalized beta window. Parity of k is immaterial for evaluation."""
    _positive(k, "k")
    if _positive(q, "q") < 2:
        raise ValueError("q must be at least two")
    return Window(k * (2 * q - 1), (2,) * k, Q(q**q, (q - 1) ** (q - 1)) ** k)


def _transpose(shape: Shape) -> Shape:
    columns = []
    h = len(shape)
    for j in range(1, shape[0] + 1):
        while shape[h - 1] < j:
            h -= 1
        columns.append(h)
    return tuple(columns)


def _shift(shape: Shape) -> tuple[int, ...]:
    return tuple(row + len(shape) - i for i, row in enumerate(shape, 1))


def _characters(shape: Shape, orders: tuple[int, ...]) -> Iterator[int]:
    """Yield (n)_j chi(j,1^{n-j})/dim as integers by the Frobenius formula."""
    conjugate = len(shape) > shape[0]
    b = _shift(_transpose(shape) if conjugate else shape)
    # Only rows with b_i >= j can contribute. A single denominator works
    # for every requested order. It is exactly cancelled before yielding.
    active = [i for i, x in enumerate(b) if x >= orders[0]]
    divisors = [prod(b[i] - y for y in b if y != b[i]) for i in active]
    common = lcm(*divisors)
    factors = tuple((b[i], common // d) for i, d in zip(active, divisors))
    for j in orders:
        total = 0
        for x, multiplier in factors:
            if x < j:
                break
            shifted = prod(x - j - y for y in b if y != x)
            if shifted:
                total += multiplier * perm(x, j) * shifted
        sign = -1 if conjugate and j % 2 == 0 else 1
        yield sign * _divide(total, common)


def cycle_ratio(n: int, rows: Iterable[int], j: int) -> Q:
    """Normalized character of one j-cycle and n-j fixed points."""
    _positive(n, "n")
    if _positive(j, "cycle length") > n:
        raise ValueError("cycle length exceeds n")
    return Q(next(_characters(_shape(n, rows), (j,))), perm(n, j))


@dataclass(frozen=True)
class Block:
    """Prepare once for many weak Schur observations at a fixed n."""

    window: Window
    n: int
    _orders: tuple[int, ...] = field(init=False, repr=False)
    _weights: tuple[int, ...] = field(init=False, repr=False)
    _unit: Q = field(init=False, repr=False)

    def __post_init__(self) -> None:
        m = self.window.degree
        if _positive(self.n, "n") < m:
            raise ValueError(f"block size n must be at least the degree {m}")
        d = self.window.coefficients()
        orders = tuple(sorted(d))
        weights = tuple(d[j] * perm(self.n - j, m - j) for j in orders)
        object.__setattr__(self, "_orders", orders)
        object.__setattr__(self, "_weights", weights)
        object.__setattr__(self, "_unit", self.window.scale / perm(self.n, m))

    def _units(self, shape: Shape) -> int:
        chars = _characters(shape, self._orders)
        return sum(w * v for w, v in zip(self._weights, chars, strict=True))

    def score(self, rows: Iterable[int]) -> Q:
        """Return one unbiased score. No information about the state is needed."""
        return self._unit * self._units(_shape(self.n, rows))

    def moments(self, spectrum: Iterable[int | Q], max_shapes: int = DEFAULT_BUDGET) -> Moments:
        """Enumerate the exact finite law at a supplied spectrum, for validation."""
        p = _spectrum(spectrum)
        n = self.n
        count = _budget(n, len(p), _positive(max_shapes, "max_shapes"))
        W = lcm(*(x.denominator for x in p))
        weights = tuple(int(W * x) for x in p)
        Z = W**n
        total = first = second = visited = 0
        peak, witness = -1, ()
        for shape, mass in _masses(n, weights):
            if mass <= 0:
                raise ArithmeticError("nonpositive mass on a supported partition")
            u = self._units(shape)
            total += mass
            first += mass * u
            second += mass * (u * u)
            visited += 1
            if abs(u) > peak:
                peak, witness = abs(u), shape
        if total != Z or visited != count:
            raise ArithmeticError("mass or partition count mismatch")
        # One summand permutes <= m letters, its square pairs <= 2m.
        # Remove all guaranteed powers before constructing any Fractions.
        Z1 = W ** min(n, self.window.degree)
        Z2 = W ** min(n, 2 * self.window.degree)
        mean = self._unit * Q(_divide(first, _divide(Z, Z1)), Z1)
        raw_second = self._unit**2 * Q(_divide(second, _divide(Z, Z2)), Z2)
        variance = raw_second - mean**2
        target, risk = self.window.trace_and_risk(p)
        if mean != target or variance * n < risk or risk < 0:
            raise ArithmeticError("trace or variance check failed")
        return Moments(count, mean, raw_second, variance, risk, self._unit * peak, witness)


@dataclass(frozen=True)
class Moments:
    shapes: int
    mean: Q
    second: Q
    variance: Q
    derivative_variance: Q
    max_abs_on_support: Q
    maximizing_shape: Shape


def _budget(n: int, d: int, limit: int) -> int:
    # Partitions of height <= d are conjugate to partitions with parts <= d.
    if d <= 2:
        count = 1 if d == 1 else n // 2 + 1
    else:
        if n // 2 + 1 > limit:
            raise ValueError("enumeration exceeds max_shapes")
        coeff = [1] * (n + 1)  # parts of size 1
        for r in range(2, min(d, n) + 1):
            for i in range(r, n + 1):
                coeff[i] += coeff[i - r]
            if coeff[n] > limit:
                break
        count = coeff[n]
    if count > limit:
        raise ValueError("enumeration exceeds max_shapes")
    return count


def _partitions(n: int, d: int, top: int) -> Iterator[Shape]:
    if n == 0:
        yield ()
    elif d:
        for row in range(min(top, n), (n - 1) // d, -1):
            for tail in _partitions(n - row, d - 1, row):
                yield (row, *tail)


def _det(a: list[list[int]]) -> int:
    """Fraction-free elimination on a fresh square matrix."""
    sign = prev = 1
    h = len(a)
    for k in range(h - 1):
        if not a[k][k]:
            pivot = next((i for i in range(k + 1, h) if a[i][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, h):
            for j in range(k + 1, h):
                a[i][j] = _divide(a[k][k] * a[i][j] - a[i][k] * a[k][j], prev)
        prev = a[k][k]
    return sign * a[-1][-1]


def _masses_general(n: int, weights: tuple[int, ...]) -> Iterator[tuple[Shape, int]]:
    # Complete homogeneous polynomials H_j in integer weights w.
    H = [1] + [0] * n
    for w in weights:
        for j in range(1, n + 1):
            H[j] += w * H[j - 1]
    facts = [1]
    for i in range(1, n + 1):
        facts.append(facts[-1] * i)
    for shape in _partitions(n, len(weights), n):
        b = _shift(shape)
        delta = prod(x - y for i, x in enumerate(b) for y in b[i + 1 :])
        dim = _divide(facts[n] * delta, prod(facts[x] for x in b))
        # Jacobi-Trudi, with H_j = 0 for j < 0.
        matrix = [
            [H[r] if r >= 0 else 0 for r in range(row - i, row - i + len(shape))]
            for i, row in enumerate(shape)
        ]
        yield shape, dim * _det(matrix)


def _masses_binary(n: int, x: int, y: int) -> Iterator[tuple[Shape, int]]:
    # Two-row specialization avoids an O(n)-entry table of large integers.
    prev, choose = 0, 1
    if x != y:
        left, right = x ** (n + 1), y ** (n + 1)
    else:
        power = x**n
    for r in range(n // 2 + 1):
        if x != y:
            schur = _divide(left - right, x - y)
            left = _divide(left, x) * y
            right = _divide(right, y) * x
        else:
            schur = (n - 2 * r + 1) * power
        yield ((n - r, r) if r else (n,)), (choose - prev) * schur
        prev, choose = choose, _divide(choose * (n - r), r + 1)


def _masses(n: int, weights: tuple[int, ...]) -> Iterator[tuple[Shape, int]]:
    if len(weights) == 1:
        yield (n,), weights[0] ** n
    elif len(weights) == 2:
        yield from _masses_binary(n, *weights)
    else:
        yield from _masses_general(n, weights)


def _parse_int(token: str) -> int:
    if not re.fullmatch(r"[0-9]+", token):
        raise ValueError("expected a nonnegative integer")
    return int(token)


def _parse_ratio(token: str) -> Q:
    if not re.fullmatch(r"[0-9]+(?:/[0-9]+)?|[0-9]*\.[0-9]+", token):
        raise ValueError("expected a nonnegative integer, fraction or finite decimal")
    if "/" in token:
        num, den = map(int, token.split("/"))
        return Q(num, _positive(den, "denominator"))
    return Q(token)


def _fixed(integer: int, digits: int) -> str:
    sign = "-" if integer < 0 else ""
    s = str(abs(integer)).zfill(digits + 1)
    return f"{sign}{s[:-digits]}.{s[-digits:]}"


def enclosure(value: Q, digits: int) -> list[str]:
    """Two closed decimal endpoints found by integer division."""
    value = _rational(value)
    if _positive(digits, "digits") > 1000:
        raise ValueError("digits exceeds 1000")
    lo, rem = divmod(value.numerator * 10**digits, value.denominator)
    return [_fixed(lo, digits), _fixed(lo + int(bool(rem)), digits)]


def _render(value: Q, digits: int, exact: bool) -> dict:
    item = {"bounds": enclosure(value, digits)}
    if exact:
        # Hex preserves large exact fractions. Decimal endpoints must fit Python's limit.
        item["ratio_hex"] = [hex(value.numerator), hex(value.denominator)]
    return item


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    actions = parser.add_subparsers(required=True, dest="action")
    for action in ("score", "moments"):
        cmd = actions.add_parser(action, allow_abbrev=False)
        setup = cmd.add_mutually_exclusive_group(required=True)
        setup.add_argument("--beta", nargs=2, type=_parse_int, metavar=("K", "Q"))
        setup.add_argument(
            "--window",
            nargs="+",
            type=_parse_int,
            metavar="INT",
            help="a followed by the positive gaps",
        )
        cmd.add_argument(
            "--scale", type=_parse_ratio, help="positive c0 for --window (default 1)"
        )
        cmd.add_argument(
            "--n", type=_parse_int, required=True, help="number of copies in one block"
        )
        if action == "score":
            cmd.add_argument(
                "--shape",
                type=_parse_int,
                nargs="+",
                required=True,
                help="positive row lengths in decreasing order, ties allowed",
            )
        else:
            cmd.add_argument(
                "--spectrum",
                type=_parse_ratio,
                nargs="+",
                required=True,
                help="exact eigenvalues summing to one",
            )
            cmd.add_argument("--max-shapes", type=_parse_int, default=DEFAULT_BUDGET)
        cmd.add_argument(
            "--digits", type=_parse_int, default=14, help="decimal places, 1 to 1000"
        )
        cmd.add_argument("--exact", action="store_true", help="include the exact ratios in hex")
    args = sys.argv[1:] if argv is None else argv
    flags = [arg.split("=", 1)[0] for arg in args if arg.startswith("--")]
    if len(set(flags)) != len(flags):
        parser.error("repeated options are ambiguous")
    opts = parser.parse_args(args)
    try:
        if not 1 <= opts.digits <= 1000:
            raise ValueError("digits must be between 1 and 1000")
        if opts.beta is not None:
            if opts.scale is not None:
                raise ValueError("--scale may only accompany --window")
            k, q = opts.beta
            if opts.n < k * (2 * q + 1):
                raise ValueError("block size n must be at least the degree")
            window = beta(k, q)
        else:
            a, *gaps = opts.window
            window = Window(a, tuple(gaps), Q(1) if opts.scale is None else opts.scale)
        block = Block(window, opts.n)
        result = {
            "n": opts.n,
            "degree": window.degree,
            "a": window.a,
            "gaps": window.gaps,
            "scale": _render(window.scale, opts.digits, opts.exact),
        }
        if opts.action == "score":
            result["shape"] = opts.shape
            result["score"] = _render(block.score(opts.shape), opts.digits, opts.exact)
        else:
            moments = block.moments(opts.spectrum, opts.max_shapes)
            result["spectrum"] = [str(x) for x in opts.spectrum]
            result["shapes"] = moments.shapes
            result["maximizing_shape"] = moments.maximizing_shape
            for name in (
                "mean",
                "second",
                "variance",
                "derivative_variance",
                "max_abs_on_support",
            ):
                result[name] = _render(getattr(moments, name), opts.digits, opts.exact)
        print(json.dumps(result, sort_keys=True, indent=2))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
