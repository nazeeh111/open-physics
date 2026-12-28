"""Integer verification of the bound with arbitrary fourth-label completions.

Run with Python 3.10 or later. The neighboring tables determine the
multipliers and a list of 14 null vectors. Indices start at zero in the
matrices. The signed coordinates in the kernel file start at one.
"""

import hashlib
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


bits = range(2)
lab = range(4)
words = range(8)
images = range(12)
xx = range(10)
N = 676
word = ((0, 3, 5, 1), (4, 7, 2, 6))
image = (0, 10, 2, 8, 9, 5, 11, 7)
blocks = {3: (3,), 4: (4,), 16: (1, 6)}


def z(i, j, k, l):
    return 100 + ((2 * i + j) * 12 + k) * 12 + l


def P(i, k):
    if k not in word[i] and k not in (1, 6):
        return None
    if k in (1, 6):
        return 6 + 2 * i + int(k == 6)
    if k in (3, 4):
        return k + 1
    return word[i].index(k)


def swap(x):
    if x < 100:
        return 10 * (x % 10) + x // 10
    i, j, k, l = (
        (x - 100) // 288,
        (x - 100) // 144 % 2,
        (x - 100) // 12 % 12,
        (x - 100) % 12,
    )
    return z(j, i, l, k)


def packs(G):
    """Pairs of equally long lists before and after one common unitary."""
    out = []
    for i in bits:
        if not set(word[i]) & set(G):
            continue
        for b in xx:
            out.append(
                (
                    [10 * word[i].index(k) + b if k in word[i] else None for k in G],
                    [10 * P(i, k) + b for k in G],
                )
            )
    for i, j, h in product(bits, bits, images):
        out.append(([z(i, j, k, h) for k in G], [z(i, j, image[k], h) for k in G]))
    return out


slots = {k: packs(v) for k, v in blocks.items()}


def entries(key):
    """The original ordered entry, before symmetrizing and exchanging the players."""
    ty = key[0]
    if ty == 0:
        q, a, b = key[1:]
        check(q in slots and 0 <= a <= b < len(slots[q]), "transfer key")
        U, V = slots[q][a], slots[q][b]
        for c in bits:
            for h, k in zip(U[c], V[c], strict=True):
                if h is not None and k is not None:
                    yield h, k, (-1) ** c
    else:
        a, b = key[1:]
        check(ty == 1 and 0 <= a < 24 and a <= b < 48, "orthogonality key")
        for l in words:
            yield 100 + 12 * a + l, 100 + 12 * b + l, 1
            if b < 24:
                yield 388 + 12 * a + l, 388 + 12 * b + l, -1


def atom(key):
    for u, v, c in entries(key):
        yield (u, v), c
        yield (v, u), c
        yield (swap(u), swap(v)), c
        yield (swap(v), swap(u)), c


class C:
    """Represent a+bt+ct², with t³=17t²+4t-4."""

    __slots__ = ("v",)

    def __init__(self, a=0, b=0, c=0):
        self.v = (F(a), F(b), F(c))

    def __bool__(self):
        return any(self.v)

    def __repr__(self):
        return repr(self.v)

    def __neg__(self):
        return C(*(-x for x in self.v))

    def __add__(self, y):
        if not isinstance(y, C):
            y = C(y)
        return C(*(a + b for a, b in zip(self.v, y.v)))

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if not isinstance(y, C):
            return C(*(x * y for x in self.v))
        a, b, c = self.v
        d, e, f = y.v
        v = c * f
        u = b * f + c * e + 17 * v
        return C(
            a * d - 4 * u,
            a * e + b * d + 4 * u - 4 * v,
            a * f + b * e + c * d + 17 * u + 4 * v,
        )

    __rmul__ = __mul__

    def at(self, h):
        a, b, c = self.v
        return (c * h + b) * h + a


zero = C()
one = C(1)
t = C(0, 1)
s = C(2, F(17, 2), F(-1, 2))
g = (s - 1 - t) * F(1, 4)


def add(d, i, u):
    if u:
        x = d.get(i, zero) + u
        if x:
            d[i] = x
        elif i in d:
            del d[i]


def base():
    """Start with the mixed overlap before the rotations and the physical contractions."""
    H = {}
    contracted = defaultdict(list)
    for a, b in product(lab, repeat=2):
        x = 10 * a + b
        add(H, (x, x), s)
        for i, j in product(bits, repeat=2):
            j0 = z(i, j, word[i][a], word[j][b])
            add(H, (x, j0), -one)
            add(H, (j0, x), -one)
    for i, j, k, l in product(bits, bits, words, words):
        old = z(i, j, k, l)
        add(H, (old, old), s * F(1, 4))
        pos = [z(i, j, image[k], image[l])]
        a, b = P(i, k), P(j, l)
        if a is not None and b is not None:
            pos.append(10 * a + b)
        if k // 2 == 2 * i + j:
            contracted[0, k % 2, l] += pos
        if l // 2 == 2 * j + i:
            contracted[1, l % 2, k] += pos
    check(len(contracted) == 32, "endpoint count")
    for r in contracted.values():
        for i, j in product(r, repeat=2):
            add(H, (i, j), -g * F(1, 4))
    return H


def matrix(c):
    H = base()
    for key, m in c.items():
        for ij, v in atom(key):
            add(H, ij, m * v)
    for (i, j), v in H.items():
        check(not (v - H.get((j, i), zero)), "symmetry")
    return H


def nulls(c):
    bycol = defaultdict(dict)
    for k, vec in enumerate(c):
        for i, val in vec.items():
            bycol[i][k] = val
    return bycol


def checknull(H, ker):
    bycol = nulls(ker)
    out = {}
    for (i, j), v in H.items():
        for k, q in bycol[j].items():
            add(out, (i, k), v * q)
    check(not out, "kernel")


def poly(t):
    return t**3 - 17 * t * t - 4 * t + 4


def bracket():
    a, b = F(38, 100), F(39, 100)
    for _ in range(96):
        c = (a + b) / 2
        if poly(c) > 0:
            a = c
        else:
            b = c
    check(poly(a) > 0 > poly(b), "bracket")
    return a, b


def rounded(H, scale=10**11, ded=1_100_000):
    lo, hi = bracket()
    R = {}
    error = defaultdict(int)
    for (i, j), v in H.items():
        R[i, j] = round(v.at(lo) * scale)
        error[i] += (hi - lo) * (abs(v.v[1]) + 2 * abs(v.v[2])) + F(1, scale)
    check(max(error.values()) < F(16, 10**11), "entry error")
    check(F(ded, scale) - max(error.values()) > F(1, 100_000), "net margin")
    print("Nonzero entries", len(H), "with maximum row error below 16/10^11")
    check(max(error.values()) < F(ded, scale), "row norms")
    for i in range(N):
        R[i, i] = R.get((i, i), 0) - ded
    return R


def blocks_of(R):
    cols = defaultdict(set)
    for (i, j), x in R.items():
        if x:
            cols[i].add(j)
    left = set(range(N))
    while left:
        done = set()
        todo = {min(left)}
        while todo:
            i = todo.pop()
            done.add(i)
            left.remove(i)
            todo |= left & cols[i]
        yield sorted(done)


def bareiss(M):
    """Use the upper triangle. The successive pivots are leading determinants."""
    prev = 1
    for k, A in enumerate(M):
        p = A[k]
        check(p > 0, ("pivot", k, p))
        for i in range(k + 1, len(M)):
            for j in range(i, len(M)):
                q, r = divmod(p * M[i][j] - A[i] * A[j], prev)
                check(r == 0, "noninteger")
                M[i][j] = q
        prev = p
    return len(M)


def pos(H, ker, ded=1_100_000):
    checknull(H, ker)
    holes = []
    for k, u in enumerate(ker):
        candidates = [
            a
            for a in sorted(u)
            if all(not v.get(a, zero) for j, v in enumerate(ker) if k != j)
        ]
        check(candidates, "singleton pivot")
        holes.append(candidates[0])
    R = rounded(H, ded=ded)
    B = list(blocks_of(R))
    comps = []
    print("Diagonal shift 11/10^6, certified lower bound 1/100000 after deletion")
    print("Null vectors", len(holes), "and components", len(B))
    for block in B:
        q = [i for i in block if i not in holes]
        if not q:
            continue
        M = [[R.get((i, j), 0) for j in q] for i in q]
        try:
            comps.append(bareiss(M))
        except ArithmeticError:
            print("bad indices", q)
            raise
    print(
        "Positive pivots",
        sum(comps),
        "in",
        len(comps),
        "nonempty components, largest order",
        max(comps),
    )
    check(
        sum(comps) + len(holes) == N and len(comps) == 68 and max(comps) == 48,
        "coverage",
    )


def data(name, digest):
    raw = Path(__file__).with_name(name).read_bytes()
    check(hashlib.sha256(raw).hexdigest() == digest, "table digest")
    return [list(map(int, line.split())) for line in raw.decode("ascii").splitlines()]


def load():
    c = {}
    for row in data(
        "multipliers.txt",
        "0022578b7cf97c555db571914d93c32836cb3ce61a670b4f717052304e229693",
    ):
        key = tuple(row[:-4])
        den = row[-1]
        check(key not in c and den > 0, "coefficient key or denominator")
        c[key] = C(*(F(k, den) for k in row[-4:-1]))
    count = Counter(k[:2] if k[0] == 0 else k[:1] for k in c)
    check(
        count == {(0, 3): 142, (0, 4): 142, (0, 16): 200, (1,): 62},
        "number of corrections",
    )
    basis = []
    used = set()
    for r in data(
        "kernel.txt", "5175a3fea65a77713d6aa727e8574bdd3a723f1c9a03e0e8c450d063e9f8bcb0"
    ):
        bag = {}
        for h in r:
            index = abs(h) - 1
            check(index in range(N) and index not in used, "disjointness")
            used.add(index)
            bag[index] = one if h > 0 else t
        check(bag, "empty vector")
        basis.append(bag)
    check(len(basis) == 14, "number of null vectors")
    return c, basis


def lost():
    forbidden = [
        10 * a + b for a, b in product(lab, repeat=2) if not (a == b or a < 2 and b < 2)
    ]
    unchanged = [10 * a + 3 for a in (6, 9)] + [30 + a for a in (6, 9)]
    return forbidden + unchanged


def comparison(c):
    H = matrix(c)
    for k in lost():
        add(H, (k, k), C(-F(1, 20)))
    return H


def branch(i, j, k, l, other):
    if other:
        return z(i, j, image[k], image[l])
    u, v = P(i, k), P(j, l)
    return 10 * u + v if u is not None and v is not None else -1


def rechecks(basis):
    """The two standard projections agree on each branch of each null vector."""
    index = list(product(bits, bits, words, words))
    uses = Counter()
    for other in [False, True]:
        cells = [branch(*idx, other) for idx in index]
        uses.update(i for i in cells if i >= 0)
        for vec in basis:
            for item, location in zip(index, cells, strict=True):
                i, j, k, l = item
                a, b = (j, i) if other else (i, j)
                d = 2 if other else 4
                left = right = zero
                if (k & d) == d * a:
                    ip, jp = (i, 1 - j) if other else (1 - i, j)
                    ch = branch(ip, jp, k ^ d, l, other)
                    left = vec.get(location, zero) + vec.get(ch, zero)
                if (l & d) == d * b:
                    ip, jp = (1 - i, j) if other else (i, 1 - j)
                    ch = branch(ip, jp, k, l ^ d, other)
                    right = vec.get(location, zero) + vec.get(ch, zero)
                check(not (left - right), ("recheck", item, other))
    check(max(uses.values()) == 4, "branch norm")


def details(basis):
    for v in basis:

        def at(j, value=v):
            return value.get(j, zero)

        check(all(not at(j) for j in lost()), "unused label")
        check(not (at(0) - at(11)) and not (at(22) - t * at(0)), "aligned")
        check(not (at(78) - t * at(1)) and not (at(87) - t * at(10)), "crossed")


def equality_pattern(basis):
    """Check all physical blocks at question 10 and the first sixteen inputs at 01."""
    table = (
        ((0, 0, 0), (5, 5, 0), (3, 3, 0), (4, 1, 3), (1, 4, 4), (7, 7, 12)),
        ((2, 0, 0), (7, 5, 0), (4, 3, 1), (6, 1, 3), (3, 4, 4), (0, 7, 3)),
        ((0, 2, 0), (5, 7, 0), (3, 4, 2), (4, 3, 3), (1, 6, 4), (7, 0, 4)),
        ((2, 2, 0), (7, 7, 0), (4, 4, 0), (6, 3, 3), (3, 6, 4), (0, 0, 13)),
    )
    expected = {
        0: (0, one),
        11: (0, one),
        22: (0, t),
        1: (3, one),
        10: (4, one),
        33: (5, t),
    }
    for i, j in product(bits, repeat=2):
        for u, (k, l, q) in enumerate(table[2 * i + j]):
            idx = z(i, j, image[k], image[l])
            check(idx not in expected, "repeated physical coordinate")
            expected[idx] = (q, t if u in (2, 5) else one)
    indices = [10 * a + b for a, b in product(lab, repeat=2)]
    indices.extend(
        z(i, j, image[k], image[l]) for i, j, k, l in product(bits, bits, words, words)
    )
    for col, vector in enumerate(basis):
        for idx in indices:
            j, c = expected.get(idx, (-1, zero))
            check(
                not (vector.get(idx, zero) - (c if j == col else zero)),
                "equality pattern",
            )
    print("Verified all 16 input blocks and the four physical rows on the kernel.")


def run():
    check(
        not (t * s - 2) and not (g * (s - 1) - 4) and not (s - 1 - t - 4 * g),
        "constants",
    )
    c, basis = load()
    H = comparison(c)
    details(basis)
    equality_pattern(basis)
    rechecks(basis)
    print("Both orientations of the Bell recheck vanish on the listed kernel.")
    pos(H, basis)
    for target in [(0, 3), (0, 4), (0, 16), (1,)]:
        found = False
        for q in c:
            if q[: len(target)] != target:
                continue
            diff = {}
            for ij, sign in atom(q):
                add(diff, ij, C(sign))
            test = H.copy()
            for ij, v in diff.items():
                add(test, ij, v)
            try:
                checknull(test, basis)
            except ArithmeticError as exc:
                if str(exc) != "kernel":
                    raise
                print("Rejected an increase by one at", q)
                found = True
                break
        check(found, "missing negative control")


if __name__ == "__main__":
    run()
