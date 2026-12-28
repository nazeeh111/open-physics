"""Build the cubic equations directly on one copy of the companion minors."""

from collections import defaultdict
from itertools import combinations

from algebra import ONE, POSITIONS, add, check, content, minus, mul, plus, term
from words import ORIGIN, PAIRS, SITES, SPECIAL, pivot_power, sign


class Restriction:
    """Test the three extra binomial conditions before using any substitution."""

    def __init__(self, chart):
        self.kind = SPECIAL.get(chart.key)
        self.evidence = {}
        if not self.kind:
            return
        a = POSITIONS[0]
        F, G, H = POSITIONS[3:]
        check(
            chart.t == [term(), term(1, F), term(1, G), term(1, H)], "phase coordinates"
        )
        if self.kind == "probability":
            check(chart.p == [term(), term(1, a), term(1, a), term()], "probabilities")
            x = {plus(plus(a, a), plus(F, G)): 1, H: 1}
        else:
            check(chart.p == [term()] * 4, "uniform probabilities")
            x = (
                {G: 1, plus(F, H): 1}
                if self.kind == "one phase"
                else {plus(F, G): 1, H: 1}
            )
        self.factor = x
        possible = set(chart.labels)
        for f in sorted(possible):
            proof = pivot_power(chart.residual[f], x)
            if proof:
                self.evidence[f] = proof
                possible.remove(f)
        check(not chart.admissible(possible), "unforced phase equation")
        self.remaining = sorted(possible)
        if self.kind == "probability":
            # a^2 F G + H = 0, a>0, and all three letters have modulus one.
            # The spin contributions of the nonzero pair shifts sum to >= 3/4.
            check(sum(1 <= d <= 6 for d in chart.spin_shifts) >= 3, "spin shifts")
        elif self.kind == "one phase":
            axes = []
            for p, q in chart.errors:
                if (p | q).bit_count() == 1 and chart.image[p] == q:
                    axes.append(chart.character(p))
            check(6 in axes, "physical diagonal rotation")
            # This operation changes just G,H by a common phase after
            # normalizing the first amplitude. It preserves all live rows.

    def apply(self, poly):
        if not self.kind:
            return poly
        check(self.kind != "probability", "closed case")
        out = {}
        for (a, b, c, f, g, h), v in poly.items():
            check((a, b, c) == (0, 0, 0), "unexpected free probability")
            if self.kind == "one phase":
                e = (0, 0, 0, f - h, 0, 0)  # G=1 and H=-1/F
            else:
                e = (0, 0, 0, f + h, g + h, 0)  # H=-FG
            add(out, term(-v if h % 2 else v, e))
        return out


def cyclic(chart, x, y, z):
    """Coefficients for the ordered triple x,y,z of graph basis labels."""
    W = dict.fromkeys(PAIRS, 0)
    for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
        shift = b ^ c ^ chart.spin
        for pair, p in chart.physical[shift]:
            W[pair] += sign(p & (shift ^ a ^ c)) * sign(c ^ shift)
    totals = {i: sum(v for s, v in W.items() if s & i) for i in SITES}
    for i, j in combinations(SITES, 2):
        v = 5 * W[i | j] - totals[i] - totals[j]
        if v:
            yield i | j, v


def put(rows, target, column, poly, scale=1, offset=ONE):
    p = rows[target].setdefault(column, {})
    add(p, poly, scale, offset)
    if not p:
        del rows[target][column]


def coefficient_rows(chart, pairs):
    """The first index is a row identifier, the second an unordered pair."""
    rows = defaultdict(dict)
    basis = defaultdict(list)
    for k, f in enumerate(chart.labels):
        basis[f].append(k)
    for f, matrix in chart.residual.items():
        for row, coeffs in enumerate(matrix):
            if not any(coeffs):
                continue
            for j in range(len(chart.labels)):
                for i, p in zip(basis[f], coeffs, strict=True):
                    key = (min(i, j), max(i, j))
                    if p and key in pairs:
                        put(rows, ("residual", f, row, j), key, p, 1 if i < j else -1)

    # Products m_u m_v / m_(u+v) are products of reference squares.
    # Clear the constant positive denominator scale^3 in every row.
    factors = []
    for mask in range(8):
        scalar = term()
        for i in range(1, 4):
            scalar = mul(scalar, chart.squares[i] if mask & ORIGIN[i] else chart.p[0])
        factors.append(scalar)

    for j, k in sorted(pairs):
        f, g = chart.labels[j], chart.labels[k]
        for u, U in chart.free[j].items():
            y = chart.reps[f] ^ chart.offsets[u]
            for v, V in chart.free[k].items():
                z = chart.reps[g] ^ chart.offsets[v]
                value = mul(U, V)
                if y ^ z == chart.spin:
                    put(rows, ("spin",), (j, k), mul(value, factors[u & v]), sign(z))
                for i, o in enumerate(ORIGIN):
                    x = chart.offsets[o]
                    if x in (y, z):
                        continue
                    # The factor of m_(o+u+v) is common to this output row.
                    common = (u & v) | (o & (u ^ v))
                    zeta = mul(value, factors[common])
                    e, s = next(iter(chart.t[i].items()))
                    for pair, b in cyclic(chart, x, y, z):
                        put(
                            rows,
                            ("cubic", x ^ y ^ z, pair),
                            (j, k),
                            zeta,
                            b * s,
                            minus(ONE, e),
                        )
    return {k: r for k, r in rows.items() if r}


def normalize(row):
    indices = sorted(row)
    ps = content([row[i] for i in indices])
    if ps[0][min(ps[0])] < 0:
        ps = [{e: -v for e, v in p.items()} for p in ps]
    return tuple((a, tuple(sorted(p.items()))) for a, p in zip(indices, ps))


def equations(chart, pairs, restriction):
    """Same xor of fibre labels in every minor occurring in one row."""
    groups = defaultdict(set)
    raw = coefficient_rows(chart, pairs)
    for index, row in raw.items():
        v = {x: restriction.apply(p) for x, p in row.items()}
        v = {x: p for x, p in v.items() if p}
        if not v:
            continue
        shifts = {chart.labels[i] ^ chart.labels[j] for i, j in v}
        check(len(shifts) == 1, ("mixed shift", index))
        groups[shifts.pop()].add(normalize(v))
    return groups
