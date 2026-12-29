"""Verify either matrix inequality for two-copy cloning using only Python 3.10+.

Usage: python3 check.py separate    or    python3 check.py joint
Matrix indices start at zero. Signed kernel data use positive one-based
indices for 1 and negative one-based indices for t.
"""

import hashlib
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


check(
    len(sys.argv) == 2 and sys.argv[1] in ("joint", "separate"),
    "expected joint or separate",
)
mode = sys.argv[1]
joint = mode == "joint"
epsilon = F(67, 250) if joint else F(1, 10)
penalty = F(1, 100000)
shift = 10000
margin = F(1, 20000000)
bits = range(2)
lab = range(4)
words = range(8)
word = ((0, 3, 5, 6), (4, 7, 2, 1)) if joint else ((0, 3, 5, 1), (4, 7, 2, 6))
rotation = 5621 if joint else 52
width = 2 if joint else 1


def layers():
    """Number new rows as the local blocks act. None denotes a structural zero."""
    pos = [[a.index(k) if k in a else None for k in words] for a in word]
    final = list(words)
    n, l = 4, 8
    rules = {}
    for gate in (5621, 4, 7, 21) if joint else (3, 4, 16, 52):
        order = list(map(int, str(gate)))
        parents = []
        for row in pos:
            old = [row[k] for k in order]
            if all(t is None for t in old):
                continue
            new = list(range(n, n + len(order)))
            n += len(order)
            for k, t in zip(order, new, strict=True):
                row[k] = t
            parents.append((old, new))
        before = [final[k] for k in order]
        after = list(range(l, l + len(order)))
        l += len(order)
        for k, t in zip(order, after, strict=True):
            final[k] = t
        rules[gate] = parents, before, after
    return pos, final, n, l, rules


physical, image, m, l0, rules = layers()
N0 = m * m + 4 * l0 * l0
npk = 2 * m + 4 * l0
N = N0 + 2 * npk
check((m, l0, N) == ((18, 16, 1548) if joint else (14, 14, 1148)), "dimensions")
images = range(l0)
xx = range(m)
nk = 12 if joint else 14
na = 4 if joint else 1


def P(i, k):
    return physical[i][k]


def z(i, j, k, l):
    return m * m + ((2 * i + j) * l0 + k) * l0 + l


def swap(x):
    if x < m * m:
        return m * (x % m) + x // m
    r = x - m * m
    return z(r // (l0 * l0) % 2, r // (l0 * l0 * 2), r % l0, r // l0 % l0)


def packs():
    # Per-player records are local to each gate. A later unitary uses the earlier output.
    slots = {}
    for k, (parents, old, new) in rules.items():
        entries = []
        for p, q in parents:
            for b in xx:
                entries.append(
                    (
                        [m * h + b if h is not None else None for h in p],
                        [m * h + b for h in q],
                    )
                )
        for i, j, b in product(bits, bits, images):
            entries.append(
                ([z(i, j, k0, b) for k0 in old], [z(i, j, k0, b) for k0 in new])
            )
        slots[k] = entries
    return slots


slots = packs()


def entries(key):
    ty = key[0]
    if ty in (0, 2, 3, 4):
        q, a, b = key[1:]
        check(q in slots and 0 <= a <= b < len(slots[q]), "transfer key")
        U, V = slots[q][a], slots[q][b]
        if ty == 0:
            for c in bits:
                for h, k in zip(U[c], V[c], strict=True):
                    if h is not None and k is not None:
                        yield h, k, (-1) ** c
        elif ty == 2:
            check(q == rotation, "reflection")
            for i, c, h0 in product(bits, bits, range(width)):
                h, k = U[c][width * i + h0], V[1 - c][width * i + h0]
                if h is not None and k is not None:
                    yield h, k, (-1) ** (i + c)
        else:
            check(q == rotation, "angle bound")
            i = ty - 3
            for p, r, h0 in product(bits, bits, range(width)):
                h, k = U[p][width * i + h0], V[r][width * i + h0]
                if h is not None and k is not None:
                    yield h, k, (-1) ** (p + r)
                h, k = U[p][width * (1 - i) + h0], V[r][width * (1 - i) + h0]
                if h is not None and k is not None:
                    yield h, k, -(epsilon**2)
    else:
        a, b = key[1:]
        check(ty == 1 and 0 <= a < 2 * l0 and a <= b < 4 * l0, "orthogonality key")
        for l in words:
            yield m * m + l0 * a + l, m * m + l0 * b + l, 1
            if b < 2 * l0:
                yield m * m + l0 * (2 * l0 + a) + l, m * m + l0 * (2 * l0 + b) + l, -1


def atom(key):
    if key[0] in (3, 4):
        ty, _, a, b = key
        i = N0 + (ty - 3) * npk
        yield (i + a, i + b), 1
        yield (i + b, i + a), 1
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
    H = {}
    contracted = defaultdict(list)
    for a, b in product(lab, repeat=2):
        x = m * a + b
        add(H, (x, x), s)
        for i, j in product(bits, repeat=2):
            j0 = z(i, j, word[i][a], word[j][b])
            add(H, (x, j0), -one)
            add(H, (j0, x), -one)

    def rev(k):
        return (k & 1) + ((k & 2) << 1) + ((k & 4) >> 1)

    for i, j, k, l in product(bits, bits, words, words):
        old = z(i, j, k, l)
        add(H, (old, old), s * F(1, 4))
        pos = [z(i, j, image[k], image[l])]
        a, b = P(i, k), P(j, l)
        if a is not None and b is not None:
            pos.append(m * a + b)
        if k // 2 == 2 * i + j:
            contracted[0, (rev(l) // 2) * 4 + 2 * (k % 2) + l % 2] += pos
        if l // 2 == 2 * j + i:
            contracted[1, 2 * k + l % 2] += pos
    check(len(contracted) == 32, "endpoint count")
    q = (1 - t) * F(1, 16)
    check(not ((s + 1) * q - g * F(1, 4)), "endpoint factor")
    for k in range(16):
        for d, e in product(bits, bits):
            for i, j in product(contracted[d, k], contracted[e, k]):
                add(H, (i, j), -q * (s if d == e else one))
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


def rounded(H, scale=10**11, ded=shift):
    lo, hi = bracket()
    R = {}
    error = defaultdict(int)
    for (i, j), v in H.items():
        R[i, j] = round(v.at(lo) * scale)
        error[i] += (hi - lo) * (abs(v.v[1]) + 2 * abs(v.v[2])) + F(1, scale)
    check(max(error.values()) < F(4, 10**10), "entry error")
    check(F(ded, scale) - max(error.values()) > margin, "net margin")
    print("Nonzero entries", len(H), "with maximum row error below 4/10^10")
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


def pos(H, ker, ded=shift):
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
    print(
        "Diagonal shift",
        F(ded, 10**11),
        "and certified margin",
        margin,
        "after deletion",
    )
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
        sum(comps) + len(holes) == N
        and (len(comps), max(comps)) == ((135, 53) if joint else (134, 62)),
        "coverage",
    )


def data(name, digest):
    raw = Path(__file__).with_name(name).read_bytes()
    check(hashlib.sha256(raw).hexdigest() == digest, "table digest")
    return [list(map(int, line.split())) for line in raw.decode("ascii").splitlines()]


def load():
    c = {}
    for row in data(
        mode + "-multipliers.txt",
        "a3b22b47e39043fd2e908924eb8db2cce954ee6ad2c22e8532f5dfd79397816d"
        if joint
        else "c41dd349115c0cfbcf4c3d718cea07db93b583ca20b31525f65a752550dd5a71",
    ):
        key = tuple(row[:-4])
        den = row[-1]
        check(key not in c and den > 0, "coefficient key or denominator")
        c[key] = C(*(F(k, den) for k in row[-4:-1]))
    count = Counter(k[:2] if k[0] != 1 else k[:1] for k in c)
    check(
        count
        == (
            Counter(
                {
                    (0, 5621): 366,
                    (0, 21): 364,
                    (3, 5621): 364,
                    (4, 5621): 364,
                    (2, 5621): 266,
                    (0, 4): 257,
                    (0, 7): 257,
                    (1,): 102,
                }
            )
            if joint
            else Counter(
                {
                    (3, 52): 292,
                    (4, 52): 292,
                    (0, 52): 292,
                    (0, 16): 288,
                    (2, 52): 208,
                    (0, 3): 206,
                    (0, 4): 206,
                    (1,): 84,
                }
            )
        ),
        "number of corrections",
    )
    basis = []
    used = set()
    for r in data(
        mode + "-kernel.txt",
        "8f16a39d416ef4f31326c30aba70012846e9b9c5de05892ad00286399306e721"
        if joint
        else "8e20048c0bf1375695291dfbf72710cf2a617f288b08f471e91216ba356be2d0",
    ):
        bag = {}
        for h in r:
            index = abs(h) - 1
            check(index in range(N) and index not in used, "disjointness")
            used.add(index)
            bag[index] = one if h > 0 else t
        check(bag, "empty vector")
        basis.append(bag)
    check(len(basis) == nk + 2 * na, "number of null vectors")
    return c, basis


def lost():
    r = [
        m * a + b for a, b in product(lab, repeat=2) if not (a == b or a < 2 and b < 2)
    ]
    for i in (2, 3):
        idx = range(6, 10) if joint else ((6, 9) if i == 3 else (11, 12))
        r += [m * a + i for a in idx] + [m * i + a for a in idx]
    check(len(set(r)) == (26 if joint else 18), "loss count")
    return r


def comparison(c):
    H = matrix(c)
    for k in lost():
        add(H, (k, k), C(-penalty))
    return H


def branch(i, j, k, l, other):
    if other:
        return z(i, j, image[k], image[l])
    u, v = P(i, k), P(j, l)
    return m * u + v if u is not None and v is not None else -1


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
    check(max(uses.values()) == 1 and len(uses) == 400, "branch norm")


def details(basis):
    """At equality the rotation fixes each occupied input."""
    copies = ((4, 2), (5, 3), (10, 2), (11, 3)) if joint else ((10, 2), (13, 2))
    zeros = range(6, 10) if joint else [11, 12]
    for v in basis:

        def at(j, value=v):
            return value.get(j, zero)

        check(all(not at(j) for j in lost()), "unused label")
        for j, a in copies:
            for b in xx:
                check(
                    not (at(m * j + b) - at(m * a + b))
                    and not (at(m * b + j) - at(m * b + a)),
                    "diagonal action",
                )
        for j in zeros:
            for b in xx:
                check(not at(m * j + b) and not at(m * b + j), "off-diagonal action")
        if joint:
            for j, b in [(17, 2), (16, 3)]:
                check(
                    not at(m * j + b) and not at(m * b + j),
                    "last block mixes occupied inputs",
                )
        else:
            check(not (at(106) - t * at(1)) and not (at(119) - t * at(m)), "crossed")


def equality_pattern(basis):
    """Check all physical blocks at question 10 and the first sixteen inputs at 01."""
    u, v, d, f, b, c, a, h, k = (
        (0, 1, 4, 5, 6, 7, 8, 10, 11) if joint else (0, 0, 1, 2, 3, 4, 5, 12, 13)
    )
    table = (
        ((0, 0, u), (5, 5, v), (3, 3, v), (4, 1, b), (1, 4, c), (7, 7, h)),
        ((2, 0, u), (7, 5, v), (4, 3, d), (6, 1, b), (3, 4, c), (0, 7, b)),
        ((0, 2, u), (5, 7, v), (3, 4, f), (4, 3, b), (1, 6, c), (7, 0, c)),
        ((2, 2, u), (7, 7, v), (4, 4, u), (6, 3, b), (3, 6, c), (0, 0, k)),
    )
    expected = {
        0: (u, one),
        m + 1: (v, one),
        2 * (m + 1): (v, t),
        1: (b, one),
        m: (c, one),
        3 * (m + 1): (a, t),
    }
    for i, j in product(bits, repeat=2):
        for rank, (k, l, q) in enumerate(table[2 * i + j]):
            idx = z(i, j, image[k], image[l])
            check(idx not in expected, "repeated physical coordinate")
            expected[idx] = (q, t if rank in (2, 5) else one)
    indices = [m * a + b for a, b in product(lab, repeat=2)]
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

    check(all(all(i < N0 for i in v) for v in basis[:nk]), "physical kernel")
    for j, v in enumerate(basis[nk:]):
        check(all((i - N0) // npk == j // na for i in v), "multiplier kernel")

    def block(k):
        return 0 if k < N0 else 1 + (k - N0) // npk

    for i, j in H:
        check(block(i) == block(j), "coupled blocks")
    details(basis[:nk])
    equality_pattern(basis[:nk])
    rechecks(basis[:nk])
    print("Both orientations of the Bell recheck vanish on the listed kernel.")
    pos(H, basis)
    # H annihilates the kernel. Raising one coefficient by 1 violates
    # this precisely when the corresponding summand does not annihilate it.
    for target in [(0, g) for g in rules] + [
        (1,),
        (2, rotation),
        (3, rotation),
        (4, rotation),
    ]:
        found = False
        for q in c:
            if q[: len(target)] != target:
                continue
            diff = {}
            for ij, sign in atom(q):
                add(diff, ij, C(sign))
            try:
                checknull(diff, basis)
            except ArithmeticError as exc:
                if str(exc) != "kernel":
                    raise
                print("Rejected an increase by one at", q)
                found = True
                break
        check(found, "missing negative control")


if __name__ == "__main__":
    run()
