"""Exact elimination on marked companion minors, with integer witnesses."""

from collections import Counter
from hashlib import sha256
from math import gcd

from algebra import check, unit
from minors import Restriction, equations
from words import Chart, parse


def combine(a, x, b, y):
    c = {j: x * v for j, v in a.items()}
    for j, v in b.items():
        z = c.get(j, 0) + y * v
        if z:
            c[j] = z
        else:
            c.pop(j, None)
    return c


def clear(row, weights, pivot, column):
    # An augmented row stores an integer combination of the original
    # equations. Normalize both halves together.
    v, w = pivot
    a, b = v[column], -row[column]
    d = gcd(a, b)
    x, y = a // d, b // d
    t = combine(row, x, v, y)
    if not t:
        return {}, {}
    u = combine(weights, x, w, y)
    d = gcd(*t.values(), *u.values())
    if d > 1:
        t = {i: z // d for i, z in t.items()}
        u = {i: z // d for i, z in u.items()}
    return t, u


def eliminate(equations):
    basis = {}
    for index, terms in enumerate(equations):
        row = {(edge, e): d for edge, p in terms for e, d in p}
        weights = {index: 1}
        while row:
            k = min(row)
            if k not in basis:
                basis[k] = row, weights
                break
            row, weights = clear(row, weights, basis[k], k)
    for k in sorted(basis, reverse=True):
        row, weights = basis[k]
        for j in list(row):
            if j != k and j in basis:
                check(j > k, "pivot order")
                row, weights = clear(row, weights, basis[j], j)
        basis[k] = row, weights
    return basis


def verify_combination(terms, weights, row):
    """Check the final identity by direct multiplication, without pivots."""
    result = Counter()
    for i, w in weights.items():
        check(0 <= i < len(terms), "source index")
        for edge, poly in terms[i]:
            for degree, coefficient in poly:
                result[edge, degree] += w * coefficient
    check({k: v for k, v in result.items() if v} == row and row, "integer witness")


def remove(terms, positive):
    pivots = eliminate(terms)
    proofs = {}
    for (edge, _), (row, comb) in pivots.items():
        if edge in proofs or any(other != edge for other, e in row):
            continue
        polynomial = {e: v for (key, e), v in row.items()}
        if not unit(polynomial, positive):
            continue
        verify_combination(terms, comb, row)
        proofs[edge] = polynomial, comb
    return proofs, len(pivots)


def verify(line, audit=None):
    chart = Chart(*parse(line))
    side = Restriction(chart)
    if audit:
        audit.parameters(chart, side)
    if side.kind == "probability":
        return ["spin", side.remaining]
    edges = chart.prune(chart.pairs())
    if not edges:
        return ["support", len(chart.labels)]
    stats = []
    while edges:
        groups = equations(chart, edges, side)
        if audit:
            audit.matrix(chart, edges, side, groups)
        dead = set()
        steps = []
        for h, rows in sorted(groups.items()):
            ordered = sorted(rows, key=lambda x: (len(x), sum(len(b) for a, b in x), x))
            proofs, rank = remove(ordered, chart.positive)
            if audit:
                audit.proofs(chart, h, ordered, proofs)
            dead.update(proofs)
            monomials = sum(len(poly) == 1 for poly, _ in proofs.values())
            digest = sha256(repr(ordered).encode("ascii")).hexdigest()
            steps.append([h, len(ordered), rank, len(proofs), monomials, digest])
        check(dead and dead <= edges, ("unresolved", chart.key, len(edges)))
        rest = chart.prune(edges - dead)
        stats.append([len(edges), len(dead), len(rest), steps])
        edges = rest
    return ["minors", len(chart.labels), stats]


def totals(records):
    c = Counter(r[0] for r in records)
    for row in records:
        if row[0] != "minors":
            continue
        c["rounds"] += len(row[2])
        for _, _, _, steps in row[2]:
            for h, n, rank, num, singles, _ in steps:
                c["systems"] += 1
                c["equations"] += n
                c["witnesses"] += num
                c["monomial witnesses"] += singles
    return dict(sorted(c.items()))
