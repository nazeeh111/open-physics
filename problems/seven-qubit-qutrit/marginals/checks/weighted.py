"""Two-copy certificate for (2,1,1,1,1,1), with all six coefficients physical."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod
from pathlib import Path
import hashlib

LEVELS = (((0, 0),), ((1, 0), (0, 1)), ((1, 1),))
LETTERS = [p for q in LEVELS for p in product(q, repeat=2)]
EPS = Fraction(1, 250000000)


def need(v, why):
    if not v:
        raise ValueError(why)


def image(x, y, spin, switch, exchange, transpose, complement):
    if spin:
        x, y = (1-y[0], x[1]), (1-x[0], y[1])
    if switch:
        y = y[::-1]
    if exchange:
        x, y = x[::-1], y[::-1]
    if transpose:
        x, y = y, x
    if complement:
        x, y = tuple(1-v for v in x), tuple(1-v for v in y)
    return LETTERS.index((x, y))


def move(w, spin=False, switch=False, sym=(0, 0, 0)):
    a = [image(*LETTERS[x], spin, switch, *sym) for x in w]
    return tuple(sorted(a[:5])) + (a[5],)


def multiplicity(w):
    return 120 // prod(factorial(t) for t in Counter(w[:5]).values())


def loss(w):
    outside = 0
    for i, j in product((0, 1), repeat=2):
        n = sum(LETTERS[v][i][j] for v in w) + LETTERS[w[5]][i][j]
        outside += n not in (3, 4)
    return outside


@cache
def key(w):
    return min(move(w, sym=s) for s in product((0, 1), repeat=3))


@cache
def polynomial(k, m, i, j):
    """m symmetric two-symbol positions and k alternating pairs."""
    a = (0,)*(m-i) + (1,)*i
    b = (0,)*(m-j) + (1,)*j
    p = Counter(tuple(sorted(1+2*r+s for r, s in zip(a, v))) for v in permutations(b))
    for _ in range(k):
        q = Counter()
        for term, c in p.items():
            q[tuple(sorted(term + (1, 4)))] += c
            q[tuple(sorted(term + (2, 3)))] -= c
        p = q
    return p


def positive(out, row):
    op, q, s, k, j, level, c, *v = row
    need(op in range(3) and q in (-1, 3) and c > 0, "type or multiplier")
    need(0 <= j <= s <= 5 and 0 <= 2*k <= 5-s and level in range(3), "diagram")
    m = 5-s-2*k
    labels = []
    for a in LEVELS[level]:
        for z in range(m+1):
            r = j + k + m-z + 2*a[0]
            t = j + k + z + 2*a[1]
            if r in (3, 4) and t in (3, 4):
                labels.append((a, z))
    need(len(v) == len(labels) and any(v), "direction length")
    for ((a, i), x), ((b, l), y) in product(zip(labels, v), repeat=2):
        if x*y == 0:
            continue
        end = LETTERS.index((a, b))
        for t, h in polynomial(k, m, i, l).items():
            w = (0,)*(s-j) + t + (5,)*j + (end,)
            p = move(w, spin=bool(op))
            need(loss(p) == 0, "positive form outside support")
            u = c*x*y*h
            src = key(p)
            # Output test evaluated in a swap eigenspace of the last qubit.
            if not op:
                out[src, 0] += u
                out[src, 1] += q*u
            else:
                dest = key(move(p, switch=True))
                r = u if op == 1 else -u
                out[dest, 0] += (1+q)*r
                out[dest, 1] += (q-3)*r
                if op == 2:
                    out[src, 0] += 6*u
                    out[src, 1] -= 6*q*u


def relation(out, mark, word, b, c):
    need(len(word) == 6 and all(x < 6 for x in word), "word")
    need(set(mark) <= set(range(6)) and b in (0, 1) and len(mark)+b <= 2, "support")
    options = []
    for i, w in enumerate(word):
        if i in mark:
            options.append([w])
        else:
            x, y = LETTERS[w]
            need(x[1] == y[1] == 0, "trace placeholder")
            options.append([w, LETTERS.index(((x[0], 1), (y[0], 1)))])
    for v in product(*options):
        src, dst = key(v), key(move(v, switch=True))
        out[dst, 0] += 3*c * (1 if b == 0 else -1)
        out[dst, 1] += 3*c * (-3 if b == 0 else -1)
        out[src, b] -= 2*c


def subtract_target(out, scale):
    # 5T - 4X where T=(tr Y)^2, X=tr(Y) tr(Y * (-sum R Z_i)).
    for x in combinations_with_replacement((0, 1, 4, 5), 5):
        for z in (0, 1, 4, 5):
            w = x + (z,)
            if loss(w):
                continue
            a = [1-2*LETTERS[i][0][0] for i in w]
            t = 5 + 4*a[-1]*sum(a[:-1])
            out[key(w), 0] -= 4 * scale * multiplicity(w) * t


def verify(folder):
    first, *records = (folder / "weighted.txt").read_text(encoding="ascii").splitlines()
    label, n = first.split()
    scale = int(n)
    need(label == "S" and scale > 0, "scale")
    out = Counter()
    num = Counter()
    for line in records:
        name, *v = line.split()
        num[name] += 1
        if name == "G":
            positive(out, list(map(int, v)))
        else:
            need(name == "E", "record")
            a, w, b, p = v
            relation(out, tuple(map(int, a)), tuple(map(int, w)), int(b), int(p))
    subtract_target(out, scale)
    rows = []
    norms = [Fraction(), Fraction(), Fraction()]
    for (w, b), c in sorted(out.items()):
        if not c:
            continue
        e = loss(w)
        need(e in (1, 2), "nonzero interior residual or excess support")
        orbit = {move(w, sym=s) for s in product((0, 1), repeat=3)}
        mass = len(orbit) * multiplicity(w) * (12 if b else 4)
        norms[e] += Fraction(c*c, mass * scale**2)
        rows.append(("".join(map(str, w)), b, e, mass, c))
    need(sum(norms) < 58074**2, "exterior bound")
    # Loss below epsilon would imply two disjoint bounds on the same observable.
    rhs = Fraction(24, 25) - (4*58074 + 40)*EPS
    need(rhs > 0 and 58074**2 * EPS/15 < rhs*rhs and 48*EPS < Fraction(1, 25),
         "separation")
    msg = "".join(" ".join(map(str, r)) + "\n" for r in rows)
    print("weighted", num["G"], "directions", num["E"], "relations", len(rows),
          "coefficients sha256", hashlib.sha256(msg.encode("ascii")).hexdigest())
    print("weighted squared norms", *norms, "sum", sum(norms), flush=True)
    return norms, rows


if __name__ == "__main__":
    verify(Path(__file__).resolve().parents[1] / "data")
