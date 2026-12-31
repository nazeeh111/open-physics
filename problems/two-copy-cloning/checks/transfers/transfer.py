"""Bounds over every choice of the four address rows for a fixed matrix input."""

from exact import (S, ZERO, ONE, GAMMA, add, sub, entry, eye, gram, ip, matrix, need, norm2,
                   prod, psd, scaled, show, sign, support, total, trace, transpose)


# The displayed lower endpoint for q* proved in the paper and effects.py.
CHARGE = entry("0.06526867195879877652888")


class Table:
    """The two symmetric matrices and one orthogonal map in the comparison."""

    def __init__(self, obj):
        required = {"X0", "X1", "U"}
        need(isinstance(obj, dict) and required <= set(obj) <= required | {"basis"},
             "supply X0, X1, U and optionally basis")
        need(isinstance(obj["U"], list) and obj["U"], "U must have positive size")
        self.n = n = len(obj["U"])
        self.unit = eye(n)
        self.zero = scaled(0, self.unit)
        x0, x1, u = (matrix(obj[key], n, n) for key in ("X0", "X1", "U"))
        need(gram(u) == self.unit, "U is not orthogonal")
        need(x0 == transpose(x0) and x1 == transpose(x1), "X0 and X1 must be symmetric")
        need(prod(x0, x1) == self.zero, "X0 X1 must vanish")
        self.u = u
        z0, z1 = prod(x0, u), prod(x1, u)
        y0, y1 = prod(transpose(u), z0), prod(transpose(u), z1)
        self.data = [x0, x1, y0, y1]
        self.N = sum((norm2(a) for a in self.data), ZERO)
        need(self.N != 0, "the two amplitudes cannot both vanish")
        self.M = ip(x0, y0)+ip(x1, y1)+2*ip(transpose(z0), z1)
        self.H = [add(x0, y0), add(z0, transpose(z1)),
                  add(transpose(z0), z1), add(x1, y1)]
        self.budget = S*self.N-4*self.M
        self.basis = matrix(obj["basis"], n, n) if "basis" in obj else self.unit
        need(gram(self.basis) == self.unit, "basis columns are not orthonormal")
        self.commutes = all(prod(a, b) == prod(b, a)
                            for a in (x0, x1) for b in (y0, y1))

    def exact_mismatch(self):
        """Both labels equal zero on the common kernel of their own list."""
        need(self.commutes, "joint labels require commuting amplitudes")
        x0, x1, y0, y1 = self.data
        p, q = support(x1), support(y1)
        x, y = add(x0, x1), add(y0, y1)
        j = sub(add(p, q), scaled(2, prod(p, q)))
        need(j == gram(j), "joint projection check")
        return norm2(prod(j, x))+norm2(prod(j, y))

    def signed(self):
        """Also allow different signs within a common absolute value block."""
        x0, x1, y0, y1 = self.data
        for a, b in [(x0, y1), (x1, y0)]:
            if prod(a, b) != prod(b, a):
                return None
        commutators = ZERO
        for a, b in [(x0, y0), (x1, y1)]:
            a2, b2 = gram(a), gram(b)
            if prod(a2, b2) != prod(b2, a2):
                return None
            commutators += norm2(sub(prod(a, b), prod(b, a)))
        j = add(prod(support(x0), support(y1)), prod(support(x1), support(y0)))
        need(gram(j) == j, "opposite-label projection")
        d = sum((norm2(prod(j, a)) for a in self.data), ZERO)
        return d/self.N, commutators/(self.N*self.N)

    def fit(self):
        """Best disjoint diagonal fit in the supplied basis. Zero is assigned label 0."""
        n0 = ZERO
        mismatch = ZERO
        for e in transpose(self.basis):
            co = [ip([e], prod([e], a)) for a in self.data]
            costs = [z*z for z in co]
            g = int(sign(costs[1]-costs[0]) > 0)
            h = int(sign(costs[3]-costs[2]) > 0)
            q = costs[g]+costs[2+h]
            n0 += q
            if g != h:
                mismatch += q
        error2 = self.N-n0
        need(sign(error2) >= 0, "projection error")
        good = sign(mismatch*mismatch-((32*46)**2)*error2*self.N) >= 0
        return error2/self.N, mismatch/self.N, good

    def describe(self):
        result = [f"Input dimension {self.n}. All entries checked in the real cubic field.",
                  "Budget for the squared endpoint term, divided by N  " +
                  show(self.budget / (GAMMA*self.N))]
        if self.commutes:
            d = self.exact_mismatch()/self.N
            result.extend(["The four amplitudes commute.",
                           "Fraction of mass on different labels  " + show(d),
                           "Lower bound for the uncorrected margin divided by N  " +
                           show(2*CHARGE*d)])
            return result, True
        signed = self.signed()
        if signed is not None:
            d, charge = signed
            result.extend(["The amplitudes have commuting squares and commute across opposite labels.",
                           "Fraction of mass on opposite nonzero labels  " + show(d),
                           "Lower bound for the uncorrected margin divided by N  " +
                           show(2*CHARGE*d + charge)])
            return result, True
        e2, d, good = self.fit()
        result += ["The four amplitudes do not commute.",
                   "Relative squared distance to the diagonal fit  " + show(e2),
                   "Different-label mass of the fit divided by original N  " + show(d)]
        if good:
            result.append("The perturbation bound covers this input.")
        return result, good


def price_bound(t, d):
    """Check I₄ ⊗ D ≥ H Hᵀ in the original coordinates, including null spaces."""
    n = t.n
    a = [r for h in t.H for r in h]
    target = [[d[i % n][j % n] if i//n == j//n else ZERO
               for j in range(4*n)] for i in range(4*n)]
    psd(sub(target, prod(a, transpose(a))), "price inequality")
    return trace(d)


def witness(t, rows):
    """Complete the contraction, then evaluate the original transpose penalty."""
    residual = sub(t.unit, total(gram(w) for w in rows))
    psd(residual, "row contraction")
    f = total(prod(w, h) for w, h in zip(rows, t.H, strict=True))
    c = [add(prod(transpose(w), f), scaled(ONE/4, prod(residual, h)))
         for w, h in zip(rows, t.H, strict=True)]
    a = sum((ip(h, b) for h, b in zip(t.H, c, strict=True)), ZERO)
    correlation = sum((ip(transpose(c[i]), c[j]) for i, j in enumerate((0, 2, 1, 3))), ZERO)
    need(sign(a-correlation) >= 0 and sign(a+correlation) >= 0, "transpose cost")
    corrected = t.budget-GAMMA*a+GAMMA*(a-correlation)/(S+1)
    return a, corrected
