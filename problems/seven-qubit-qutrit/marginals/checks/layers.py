"""Verify the five ordinary layer inequalities with exact integer contractions."""
import hashlib
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement as multi, product
from math import comb, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import operators as op

# Table in the paper. The first entry is the smallest orbit of one allowed string
# including its unmeasured qubits. The last three are strict upper bounds.
TABLE = {
    3: (96, 5, 125000, 129000),
    4: (32, 13, 20200, 30000),
    5: (80, 4, 98500, 114000),
    6: (30, 12, 22000, 36000),
    7: (70, 4, 72200, 132000),
}
EPS = Fraction(1, 250000000)
NEED = op.need


def load(file):
    """Read length-delimited lists, with the last vector index varying fastest."""
    sections = {}
    lines = iter(file.read_text(encoding="ascii").splitlines())
    for line in lines:
        code, *v = line.split()
        if code == "M":
            m, t = map(int, v)
            NEED(m in TABLE and m not in sections and t > 0, "slice header")
            blocks, relations = [], []
            sections[m] = (t, blocks, relations)
        elif code == "B":
            kind, name, h, j, count, size = v
            a, h, j, count, size = map(int, (kind, h, j, count, size))
            NEED(a in range(3) and 0 <= 2*j <= h <= 7-m, "test type")
            NEED(count > 0 and size > 0, "empty test")
            vectors = [list(map(int, next(lines).split())) for _ in range(count)]
            NEED(all(len(w) == size and any(w) for w in vectors), "test vector")
            blocks.append((a, name, h, j, vectors))
        else:
            NEED(code == "E", "unknown record")
            k, s, t, z = v
            relations.append((int(k), bytes.fromhex(s),
                              b"" if t == "-" else bytes(map(int, t)), int(z)))
    NEED(sections.keys() == TABLE.keys(), "missing layer case")
    return sections


@cache
def target(w, spin, g):
    return op.change(op.change(w, op.TAU) if spin else w, op.COL[g])


class Slice:
    def __init__(self, m):
        self.m, self.u = m, 7-m
        self.allowed = ((m-1)//2, (m+1)//2 if m % 2 else m//2)
        self.group = tuple(op.symmetries(m))
        self.terms = Counter()
        self.orbits = {}
        self.weights = {}
        self.loss = {}

    def locate(self, w, v):
        """Each signed orbit contributes one squared coefficient divided by its mass."""
        pair = w, v
        if pair in self.orbits:
            return self.orbits[pair]
        signs = {}
        odd = v.count(4) % 2
        for g, h, sign in self.group:
            p = op.change(w, g), op.change(v, h)
            a = sign if odd else 1
            signs[p] = a if signs.get(p, a) == a else 0
        key = min(signs)
        ref = signs[key]
        for p, s in signs.items():
            self.orbits[p] = (key, s * ref)
        self.weights[key] = (len(signs) * op.multiplicity(w) * op.multiplicity(v)
                             * prod(op.WEIGHT[j] for j in v))
        self.loss[key] = sum(sum(op.LETTERS[g][i][j] for g in w) not in self.allowed
                             for i, j in product(range(2), op.SLOTS))
        return key, ref

    def add(self, w, v, value):
        key, sign = self.locate(w, v)
        if sign:
            self.terms[key] += value * sign

    def trace(self, multiplier):
        for row in multi(op.DIAGONAL, self.m):
            w = bytes(row)
            key, sign = self.locate(w, bytes(self.u))
            if self.loss[key] == 0:
                self.terms[key] += sign * 8**self.u * op.multiplicity(w) * multiplier

    def block(self, kind, name, h, t, vectors):
        shape, pairs = op.labels(self.m, self.allowed, kind, name)
        n = h - 2*t + 1
        size = n * len(pairs)
        NEED(size == len(vectors[0]), "incompatible vector length")
        # The quadratic form of a vector uses the full symmetric matrix. The
        # strictly lower triangle accounts for a term and its transpose.
        gram = [[sum(v[i]*v[j] for v in vectors) for j in range(i+1)] for i in range(size)]
        for r, left in enumerate(pairs):
            for c in range(r+1):
                pol = op.measured(shape, left, pairs[c])
                for g, factor in op.TESTS[kind]:
                    Q = op.unmeasured(self.u, h, t, g, kind != 0)
                    B = Counter()
                    for p, q in product(range(n), repeat=2):
                        i, j = n*r + p, n*c + q
                        if j > i or not gram[i][j]:
                            continue
                        a = factor * gram[i][j] * (1 if i == j else 2)
                        for v, x in Q[p][q].items():
                            B[v] += x*a
                    nz = [(v, x) for v, x in B.items() if x]
                    if nz:
                        for w, v in pol:
                            cell = target(w, kind != 0, g)
                            for label, x in nz:
                                self.add(cell, label, v*x)

    def equation(self, k, w, v, scalar):
        NEED(len(w) == self.m and all(b < 20 for b in w), "measured word")
        NEED(len(v) == self.u and all(b < 5 for b in v), "unmeasured word")
        NEED(0 <= k <= 2 and k+sum(i not in (0, 2) for i in v) <= 2, "support")
        opts = []
        for i in w[k:]:
            x, y = op.LETTERS[i]
            NEED(x[1] == y[1] == 0, "partial trace placeholder")
            bits = tuple((r[0], 1, r[2]) for r in (x, y))
            opts.append((i, op.LETTERS.index(bits)))
        right = op.trace_action(v)
        for b in product(*opts):
            src = bytes(sorted(w[:k]+bytes(b)))
            dest = op.change(src, op.COL[1])
            for j, a in right:
                self.add(dest, j, 3*a*scalar)
            self.add(src, v, -scalar * 2**self.u)

    def report(self, scale):
        norms = [Fraction(0) for _ in range(3)]
        rows = []
        for key, v in sorted(self.terms.items()):
            if not v:
                continue
            e = self.loss[key]
            NEED(e in (0, 1, 2), "too many exterior strings")
            w = self.weights[key]
            norms[e] += Fraction(v*v, w * scale**2)
            rows.append((key[0].hex(), key[1].hex() or "-", e, w, v))
        return norms, rows


def margin(m, norms):
    L, a, b, c = TABLE[m]
    ball = [comb(m, w) * 2**(7-m) for w in ((m-1)//2, m//2 + m % 2)]
    NEED(L == (sum(ball) if m % 2 else min(ball)), "orbit size")
    for n, bound in zip(norms, (a, b, c)):
        NEED(n < bound**2, "failed squared norm bound")
    # sqrt(x)+sqrt(y) < z, checked with the sign conditions before squaring.
    x = Fraction(a*a, 9*L)
    y = 2*EPS*b*b / (3*L)
    z = (1-EPS)**3 - 4*c*EPS
    NEED(z > 0 and z*z > x+y and (z*z-x-y)**2 > 4*x*y, "gap too small")


def fingerprint(rows):
    msg = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    return hashlib.sha256(msg.encode("ascii")).hexdigest()


def compute(m, section):
    t, tests, eqs = section
    S = Slice(m)
    S.trace(t)
    for test in tests:
        S.block(*test)
    NEED(all(S.loss[key] == 0 for key, w in S.terms.items() if w), "exterior PSD entry")
    for eq in eqs:
        S.equation(*eq)
    norms, rows = S.report(t)
    margin(m, norms)
    print("m", m, "blocks", len(tests), "directions", sum(len(v[-1]) for v in tests),
          "relations", len(eqs), "coefficients", len(rows), "sha256", fingerprint(rows),
          flush=True)
    print("squared norms", *norms, flush=True)
    return norms, rows


def verify(folder):
    for m, section in load(folder / "layers.txt").items():
        compute(m, section)


if __name__ == "__main__":
    verify(Path(__file__).resolve().parents[1] / "data")
