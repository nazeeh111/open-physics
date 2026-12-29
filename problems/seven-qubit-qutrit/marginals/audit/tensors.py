"""Independent full-cell coordinates for the vector expansion and the partial traces."""
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod
import hashlib


def check(v, reason):
    if not v:
        raise ArithmeticError(reason)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def orbit_count(w):
    return factorial(len(w)) // prod(factorial(i) for i in Counter(w).values())


def put(z, pattern):
    return sum(((z >> b) & 1) << i for i, b in enumerate(pattern))


def trits(k):
    # Tuples of the physical copy bits at a site, encoded with bit zero first.
    basis = [1 << i for i in range(k)]
    levels = [[0], basis]
    if k == 3:
        levels.append([7-t for t in basis])
    levels.append([(1 << k)-1])
    return [p for l in levels for p in product(l, repeat=2)]


def transform(rows, k, flip, g):
    """Compute the transpose and conjugation entry by entry at a single site."""
    out = []
    for x, y in rows:
        if flip:
            x, y = x & ~1 | (1 - y % 2), y & ~1 | (1 - x % 2)
        out.append(rows.index((x, put(y, g))))
    return tuple(out)


def select(v, col):
    return tuple(v[i] for i in col)


class Local:
    def __init__(self, k):
        self.k = k
        self.physical = trits(k)
        self.id = tuple(range(k))
        self.swap = (1, 0) + self.id[2:]
        R = self.physical
        # Explicit fixed matrices on the subspace of equal row/column weight.
        mats = [tuple(int(x == y) for x, y in R)]
        for missing in (range(3) if k == 3 else [2]):
            z = [i for i in range(k) if i != missing]
            i, j = z
            rows = []
            for x, y in R:
                zz = 1 if (x >> i ^ x >> j) & 1 == 0 else -1
                flip = 1 << i | 1 << j
                rows.append(-zz if x == y else zz-1 if x^y == flip else 0)
            mats.append(tuple(rows))
        if k == 3:
            P = (1, 2, 4)
            m = []
            for x, y in R:
                if x.bit_count() == 2:
                    x, y = x^7, y^7
                if x == y:
                    m.append(0)
                else:
                    m.append(2 if (P.index(x)+1) % 3 == P.index(y) else -2)
            mats.append(tuple(m))
        self.basis = mats
        self.norm = tuple(dot(b, b) for b in mats)
        for i, a in enumerate(mats):
            for b in mats[:i]:
                check(dot(a, b) == 0, "local orthogonality")
        self.letters = [bytes([j]) for j in range(len(mats))]
        self.table = {}
        for flip in (False, True):
            for g in permutations(range(k)):
                self.table[flip, g] = transform(R, k, flip, g)
        self.actions = tuple(self.symmetry())
        # Recover each coefficient with one Pauli tensor as a dual. For the
        # alternating tensor use X, iY, Z in that order.
        select_rows = []
        for i in range(len(mats)):
            def pauli(x, y):
                if i == 0:
                    return int(x == y)
                if i == 4:
                    return (-1)**(((x >> 1) ^ (x >> 2)) & 1) if x^y == 3 else 0
                if x != y:
                    return 0
                bits = x if k == 2 else x & ~(1 << (i-1))
                return (-1)**bits.bit_count()
            p = tuple(pauli(x, y) for x, y in R)
            den = dot(p, mats[i])
            check(den and all(j == i or dot(p, b) == 0 for j, b in enumerate(mats)),
                  "Pauli coefficient selector")
            row = []
            for v, b in enumerate(mats):
                t = 2 * dot(p, select(b, self.table[False, self.swap]))
                check(t % den == 0, "column dual")
                if t:
                    row.append((v, t//den))
            select_rows.append(row)
        self.dual = select_rows

    def symmetry(self):
        for p in permutations(range(self.k)):
            for rev in (False, True):
                levels = [(put(x, p), put(y, p)) for x, y in self.physical]
                if rev:
                    levels = [(y, x) for x, y in levels]
                table = [self.physical.index(v) for v in levels]
                signed = {}
                for j, b in enumerate(self.basis):
                    v = select(b, table)
                    for i, c in enumerate(self.basis):
                        if v == c:
                            signed[i] = (j, 1)
                        if v == tuple(-q for q in c):
                            signed[i] = (j, -1)
                check(len(signed) == len(self.basis), "basis closure")
                cs = bytes(signed[i][0] for i in range(len(signed))).ljust(256, b"\0")
                signs = [i for i, (_, a) in signed.items() if a == -1]
                check(not signs or signs == [4], "unexpected signed symbols")
                for flip in (False, True):
                    cells = levels
                    if flip:
                        mask = 2**self.k - 1
                        cells = [(x^mask, y^mask) for x, y in levels]
                    at = bytes(self.physical.index(r) for r in cells).ljust(256, b"\0")
                    yield flip, at, cs, bool(signs)

    @cache
    def lift(self, tags):
        out = Counter()
        for items in product(*(self.dual[s] for s in tags)):
            out[bytes(sorted(t for t, _ in items))] += prod(a for _, a in items)
        return out.items()

    @cache
    def evaluate(self, w, spin, p):
        """The computational matrix element on all unused sites."""
        options = []
        for j in w:
            i = self.table[spin, p][j]
            x, y = self.physical[j]
            # The two matrix elements of iY are real and have opposite signs.
            sign = (-1)**((x+y) % 2) if spin else 1
            options.append([(r, sign*b[i]) for r, b in enumerate(self.basis) if b[i]])
        out = Counter()
        for items in product(*options):
            out[bytes(sorted(t for t, _ in items))] += prod(v for _, v in items)
        return out.items()


class Ledger:
    def __init__(self, k, m):
        self.m = m
        self.k = k
        self.u = 7-m
        self.a = Local(k)
        self.coeff = Counter()
        self.group = [z for z in self.a.actions if k == 2 or m%2 or not z[0]]
        self.index = {}
        self.sizes = {}

    def order(self, w):
        if self.k == 2:
            return bytes(sorted(w[:5])) + w[5:]
        return bytes(sorted(w))

    def add(self, w, v, a):
        if not a:
            return
        k = w, v
        if k not in self.index:
            plus, minus = set(), set()
            for _, u, b, neg in self.group:
                dest = (self.order(w.translate(u)), bytes(sorted(v.translate(b))))
                (minus if neg and v.count(4) % 2 else plus).add(dest)
            pos = plus | minus
            best = min(pos)
            s = 0 if plus & minus else 1 if best in plus else -1
            for x in plus:
                self.index[x] = best, s
            for x in minus:
                self.index[x] = best, -s
            d = orbit_count(w[:5] if self.k == 2 else w) * orbit_count(v)
            self.sizes[best] = len(pos) * d * prod(self.a.norm[j] for j in v)
        rep, sign = self.index[k]
        self.coeff[rep] += sign*a

    def relation(self, mark, measured, tags, mult):
        check(len(measured) == self.m and len(tags) == self.u, "equation inputs")
        cost = len(mark) + sum(j not in ((0, 2) if self.k == 3 else (0,)) for j in tags)
        check(cost <= 2, "too many sites in a partial trace")
        swapped = self.a.table[False, self.a.swap]
        choices = []
        for i, j in enumerate(measured):
            x, y = self.a.physical[j]
            if i in mark:
                choices.append([j])
            else:
                check((x|y)&2 == 0, "bad identity slot")
                choices.append([j, self.a.physical.index((x+2, y+2))])
        p = Counter(self.order(bytes(h)) for h in product(*choices))
        for w, n in p.items():
            self.add(w, tags, -mult*n*2**self.u)
            dest = self.order(bytes(swapped[i] for i in w))
            for v, z in self.a.lift(tags):
                self.add(dest, v, 3*mult*n*z)

    def exterior(self, w):
        counts = []
        for pos in range(2):
            for slot in range(self.k):
                bits = [1-2*((self.a.physical[i][pos] >> slot) & 1) for i in w]
                h = sum(bits) + (bits[-1] if self.k == 2 else -(1-self.m%2))
                counts.append(abs(h) != 1)
        return sum(counts)

    def checksum(self):
        codes = []
        sums = [Fraction() for _ in range(3)]
        for key, a in sorted(self.coeff.items()):
            if a == 0:
                continue
            w, v = key
            d, e = self.sizes[key], self.exterior(w)
            check(e <= 2, "exterior entry")
            sums[e] += Fraction(a*a, d)
            if self.k == 3:
                codes.append(f"{w.hex()} {v.hex() or '-'} {e} {d} {a}\n")
            else:
                codes.append(f"{''.join(map(str, w))} {v[0]} {e} {d} {a}\n")
        digest = hashlib.sha256("".join(codes).encode("ascii")).hexdigest()
        print("audit", self.k, self.m, len(codes), digest, flush=True)
        return sums, digest
