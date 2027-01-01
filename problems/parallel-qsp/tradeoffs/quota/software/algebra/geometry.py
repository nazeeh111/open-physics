"""Locate a finite set of algebraic candidates for the balanced quota problem.

All boundary comparisons use rationals or the explicit real roots of
quadratics. No floating point or generic-position assumption is used.
"""

from fractions import Fraction as F
from itertools import combinations
from typing import NamedTuple

from exact import (
    add,
    canonical,
    cuts,
    diffquot,
    mul,
    quadratic_roots,
    remove_roots,
    scale,
    squarefree,
    trim,
)


class Site(NamedTuple):
    a: F
    h: F
    count: int

    def poly(self):
        return self.a * self.a + self.h, -2 * self.a, 1


def parts(values):
    return tuple(q.count for q in values)


def weight_order(a, b):
    """Same as sorting a/b, including infinite ratios and endpoints."""
    return sorted(range(len(a)), key=lambda i: F(a[i], a[i] + b[i]))


def order_at(sites, x, y):
    if x == y:
        raise ArithmeticError("expected a point off the diagonal")
    return weight_order(*[[(t - z.a) ** 2 + z.h for z in sites] for t in (x, y)])


def canonical_row(order, counts, j):
    """R_j consists of positions 1..j-1 and 2j..m+j inclusive."""
    m = sum(counts) // 2
    row = [0] * len(counts)
    p = 0
    for i in order:
        q = p + counts[i]
        row[i] = max(0, min(q, j - 1) - p) + max(0, min(q, m + j) - max(p, 2 * j - 1))
        p = q
    return tuple(row)


def strict_rows(order, counts):
    """At a strict point, the odd prefix 2j-1 must end at a site boundary."""
    m, p = sum(counts) // 2, 0
    for i in order[:-1]:
        p += counts[i]
        if p % 2 and p < 2 * m:
            j = (p + 1) // 2
            yield j, canonical_row(order, counts, j)


def endpoint_indices(order, counts):
    """All extrema of the geometric runs of the canonical prices."""
    m = sum(counts) // 2
    p = 0
    out = {1, m}
    for i in order[:-1]:
        p += counts[i]
        out.update(j for j in (p + 1, p - m, p // 2 + 1, (p + 1) // 2) if 1 < j < m)
    return sorted(out)


def power_product(values, counts):
    a = b = 1
    for v, k in zip(values, counts, strict=True):
        if k:
            a *= v.numerator**k
            b *= v.denominator**k
    return F(a, b)


def price(a, b, counts):
    """Compute the monotone max-min functional on nonnegative site data."""
    if any(not (u or v) for u, v in zip(a, b, strict=True)):
        return F(0), 0, ()
    order = weight_order(a, b)
    best, winner = F(-1), 0
    for j in endpoint_indices(order, counts):
        r = canonical_row(order, counts, j)
        z = power_product(a, r) * power_product(b, complement(counts, r))
        if z > best:
            best, winner = z, j
    return best, winner, tuple(order)


def complement(counts, r):
    return tuple(n - a for n, a in zip(counts, r, strict=True))


class Graph(NamedTuple):
    # The tuple entries store N and D in ascending coefficient order.
    numerator: tuple
    denominator: tuple

    def at(self, x):
        a, b = self.numerator
        c, d = self.denominator
        u = c + d * x
        return (a + b * x) / u if u else None

    def equality(self, other):
        return add(
            mul(self.numerator, other.denominator),
            scale(mul(other.numerator, self.denominator), -1),
        )

    def pullback(self, z):
        f = add(self.numerator, scale(self.denominator, -z.a))
        return add(mul(f, f), scale(mul(self.denominator, self.denominator), z.h))


DIAGONAL = Graph((0, 1), (1, 0))
EDGES = {Graph((v, 0), (1, 0)) for v in (-1, 1)}


def graphs(sites):
    """One representative for each coincident switch graph."""
    result = set()
    for u, v in combinations(sites, 2):
        q, p, _ = u.poly()
        t, s, _ = v.poly()
        # (Q_i(x)Q_j(y)-Q_j(x)Q_i(y))/(x-y) = Axy+B(x+y)+C.
        c, b, a = (canonical((p * t - s * q, t - q, s - p)) + (0, 0))[:3]
        if b * b <= a * c:
            raise ArithmeticError("distinct sites must give a nondegenerate graph")
        result.add(Graph((-c, -b), (b, a)))
    return sorted(result)


class Arrangement(NamedTuple):
    rows: tuple
    arcs: tuple
    vertices: tuple
    switches: int
    samples: int


def arrangement(sites, all_arcs=False):
    """Visit the two adjacent orders of every open graph piece.

    The two horizontal square edges suffice. Every open face has a
    horizontal edge or a switching graph at one end of a generic vertical
    slice. Two ends cannot both lie on the diagonal.
    """
    counts = parts(sites)
    curves = graphs(sites)
    used = curves + sorted(EDGES)
    breaks = {g: set() for g in used}
    for g, q in combinations(used, 2):
        keys = quadratic_roots(g.equality(q))
        breaks[g].update(keys)
        breaks[q].update(keys)
    rows, arcs, vertices = set(), set(), set()
    samples = 0
    for g in used:
        diagonal = quadratic_roots(g.equality(DIAGONAL))
        poles = quadratic_roots(g.denominator)
        for left, x, right in cuts(breaks[g] | diagonal | poles):
            y = g.at(x)
            if y is None or abs(y) > 1:
                continue
            for key in (left, right):
                if key not in diagonal and key not in poles:
                    vertices.add((g, key))
            heights = {x, F(-1), F(1)}
            for q in curves:
                v = q.at(x)
                if v is not None:
                    heights.add(v)
            sides = []
            if y > -1:
                sides.append((y + max(v for v in heights if v < y)) / 2)
            if y < 1:
                sides.append((y + min(v for v in heights if v > y)) / 2)
            maps = []
            for v in sides:
                samples += 1
                order = order_at(sites, x, v)
                branches = dict(strict_rows(order, counts))
                maps.append(branches)
                rows.update(branches.values())
            if g not in EDGES:
                # At a strict point on an arc the quota gap survives on
                # both sides. If its row is unchanged the smooth product
                # must have an unconstrained local maximum there.
                a, b = maps
                for j in a.keys() & b.keys():
                    if all_arcs or a[j] != b[j]:
                        arcs.add((g, a[j]))
    return Arrangement(
        tuple(sorted(rows)),
        tuple(sorted(arcs)),
        tuple(sorted(vertices)),
        len(curves),
        samples,
    )


def critical(terms, exclude=()):
    """Derivative equation away from numerator zeros and denominator poles."""
    terms = [(p, w) for p, w in terms if w]
    poly = diffquot(terms)
    if len(poly) < 2:
        return ()
    # Match the open interval used by isolate, including in the gcd
    # test that certifies equal stationary coordinates.
    poly = remove_roots(squarefree(poly), (-1, 0, 1))
    for p in [exclude, *(p for p, w in terms)]:
        if p:
            poly = remove_roots(poly, canonical(p))
        if len(poly) < 2:
            return ()
    return poly


def univariate(sites, row):
    return critical([(q.poly(), w) for q, w in zip(sites, row, strict=True)])


def along(sites, row, g):
    """Substitute y=N/D into one row and clear the logarithmic derivative."""
    terms = []
    for z, k in zip(sites, row, strict=True):
        terms.extend(((z.poly(), k), (g.pullback(z), z.count - k)))
    terms.append((trim(g.denominator), -2 * (sum(parts(sites)) - sum(row))))
    return critical(terms, g.equality(DIAGONAL))
