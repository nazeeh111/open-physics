"""Second calculation by explicit Pauli action on three bits and signed binary strings.

This file does not import the determinant checker. It evaluates the positive
forms and the error-correction identities from the multiplication table.
"""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import product, combinations_with_replacement
from math import comb, gcd
from pathlib import Path
import sys


FOLDER = Path(__file__).resolve().parents[1] / "data"
ID, SWAP, FAR = (0, 1, 2), (1, 0, 2), (2, 1, 0)
CYCLES = (1, 2, 0), (2, 0, 1)


def require(flag, reason):
    if not flag:
        raise ValueError(reason)


def kind(p, q):
    if p == q:
        return int(p != 0)
    if not q:
        return 2
    return 3 if not p else 4


def phase(p, q):
    if not p or not q or p == q:
        return 0
    return 1 if (q-p) % 3 == 1 else 3


def act(p, q, word):
    """Apply the phase-corrected Pauli triple to one ket."""
    sign = -phase(p, q)
    row = word
    for j, a in enumerate([p, q, p ^ q]):
        mask = 4 >> j
        if a == 1 or a == 2:
            row ^= mask
        if a == 2:
            sign += 1
        if a >= 2 and (word & mask):
            sign += 2
    require(sign % 2 == 0, "phase")
    return row, (1 if sign % 4 == 0 else -1)


@cache
def local(order, transpose):
    # One table for each of the four input/output positions in the
    # two-dimensional sector, then one for the unexcited state.
    tables = [Counter() for _ in range(5)]
    coords = {0: [(2, 1)], 1: [(0, 1), (1, 1)],
              2: [(0, -1), (1, 1)], 4: [(1, -2)]}
    for u, p, q in product(range(8), range(4), range(4)):
        moved = sum(((u >> (2-i)) & 1) << (2-a) for a, i in enumerate(order))
        y, a = act(p, q, moved)
        x = u
        if transpose:
            if (x ^ y) & 4:
                a = -a
            x, y = (x & 3) | ((y & 4) ^ 4), (y & 3) | ((x & 4) ^ 4)
        for i, b in coords.get(y, ()):
            for j, d in coords.get(x, ()):
                if (i == 2) == (j == 2):
                    tables[4 if i == 2 else 2*i+j][kind(p, q)] += a*b*d
    return tables


def extend(poly, letter):
    out = Counter()
    for word, a in poly.items():
        for l, b in letter.items():
            if b:
                out[tuple(sorted(word+(l,)))] += a*b
    return {w: a for w, a in out.items() if a}


@cache
def term(order, transpose, pattern):
    p = {(): 1}
    for group, n in zip(local(order, transpose), pattern):
        for _ in range(n):
            p = extend(p, group)
    return p


@cache
def vectors(r, k):
    v = []
    for w in product(range(2), repeat=r):
        if all(w[2*i] != w[2*i+1] for i in range(k)):
            v.append((w, sum(w[2*k:]), (-1)**sum(w[:2*k:2])))
    return v


@cache
def bank(order, transpose, n, r, k):
    mult = Counter()
    for x, i, a in vectors(r, k):
        for y, j, b in vectors(r, k):
            pair = tuple(2*u+v for u, v in zip(x, y))
            mult[i, j, tuple(pair.count(t) for t in range(4))+(n-r,)] += a*b
    out = defaultdict(Counter)
    for (i, j, shape), a in mult.items():
        if a:
            for w, b in term(order, transpose, shape).items():
                out[i, j][w] += a*b
    for key, c in out.items():
        require(all(v % (1 << k) == 0 for v in c.values()), "normalization")
        out[key] = {w: v >> k for w, v in c.items() if v}
    return out


@cache
def translate(w):
    """Left exchange. Transpose relates this to the right exchange.

    Each alternating letter changes sign under transpose. Input terms
    have even alternating parity, so an odd output only negates the
    homogeneous equation. All supplied split words have even parity.
    """
    p = {(): 1}
    for j in w:
        x, y = ((0, 0), (1, 1), (1, 0), (0, 1), (1, 2))[j]
        single = Counter()
        for t in range(4):
            single[kind(t, t ^ x ^ y)] += (-1)**phase(t, x)
        p = extend(p, single)
    return p


@cache
def coord(c, a, b):
    t = a.count(4), b.count(4)
    if sum(t) % 2:
        return None
    slots = []
    for i, d in enumerate(c):
        u, v = (sum(l not in (0, 3-i) for l in w) for w in (a, b))
        if d and (u % 2 or v):
            return None
        slots.append((d if u or v else 0, u, v))
    return t, tuple(sorted(slots))


ZERO = coord((0, 0, 0), (0,)*7, ())


def compact(row):
    return {k: v for k, v in row.items() if k is not None and v}


def add(d, src, factor):
    for w, n in src.items():
        d[w] += factor*n


def weight(i, j, c=(0, 0, 0), split=True):
    x, y = (3, 4) if split else (7, 0)
    label = coord(c, (1,)*i+(0,)*(x-i), (1,)*j+(0,)*(y-j))
    return compact({label: comb(x, i)*comb(y, j)*3**(i+j)})


def identity(c, a, b, rank):
    d, e, _ = c
    row = Counter()
    if d == e:
        row[coord(c, a, b)] -= 128
    scale = (3 if not d else rank) if d == e else 1
    for u, n in translate(a).items():
        for v, m in translate(b).items():
            row[coord(c, u, v)] += n*m*scale
    return compact(row)


def form(fields, rank, split):
    kind, label = fields[:2]
    r, k = map(int, fields[2:4])
    c = tuple(map(int, label)) if label != "-" else ()
    if split:
        s, l, coeff, *vec = map(int, fields[4:])
    else:
        s, l = 0, 0
        coeff, *vec = map(int, fields[4:])
    require(coeff > 0 and any(vec), "positive ray")
    row = Counter()
    if kind == "A":
        require(not c and len(vec) == 2 and s == l == 0, "square label")
        for i, j in product(range(2), repeat=2):
            add(row, weight(r, k, (i, j, 0), split), vec[i]*vec[j])
        return coeff, compact(row)
    n = 3 if split else 7
    require(0 <= 2*k <= r <= n and 0 <= 2*l <= s <= 7-n, "diagram")
    left, right = r+1-2*k, s+1-2*l
    count = 2 if kind == "c" else 1
    require(len(vec) == count*left*right and all(d in (0, 1) for d in c),
            "coordinates")
    require(len(c) == (1 if kind == "c" else 3), "state labels")
    if split:
        require(kind in "cmt", "split type")
    if kind in "bdtu":
        d = 0 if kind in "bt" else 1
        require(c[:2] == (d, d) and (kind in "bd" or c[2] == d), "repeated state")
    coeffs = {"m": [1], "q": [1], "c": [0, 1],
              "b": [3, -1], "d": [rank, -1], "t": [8, -3, -3, 1, 1],
              "u": [rank*rank-1, -rank, -rank, 1, 1]}[kind]
    for order, scale in zip((ID, SWAP, FAR, *CYCLES), coeffs):
        if not scale:
            continue
        A = bank(order, kind != "m", n, r, k)
        B = bank(order, kind != "m", 7-n, s, l)
        for f, g in product(range(count), repeat=2):
            lab = (g, f, *c) if count == 2 else c
            for (i, j), aa in A.items():
                small = Counter()
                for (u, v), bb in B.items():
                    x = vec[(f*left+i)*right+u]
                    y = vec[(g*left+j)*right+v]
                    if x*y:
                        add(small, bb, x*y)
                for a, p in aa.items():
                    for b, q in small.items():
                        if p*q:
                            row[coord(lab, a, b)] += p*q*scale
    return coeff, compact(row)


def eliminate(rows, residual):
    pivots = {}
    for h in [*rows, residual]:
        v = compact(h)
        while v:
            k = min(v)
            if k not in pivots:
                require(h is not residual, "residual is not a consequence")
                pivots[k] = v
                break
            w = pivots[k]
            u, t = v[k], w[k]
            v = {a: t*v.get(a, 0)-u*w.get(a, 0) for a in v.keys() | w.keys()}
            d = gcd(*v.values()) or 1
            v = {a: b//d for a, b in v.items() if b}
    return len(pivots)


def direction_hash(h, row):
    h.update((repr(sorted(row.items()))+"\n").encode("ascii"))


def spin_check(rank):
    lines = (FOLDER / ("rank%d.txt" % rank)).read_text("ascii").splitlines()
    first, arg, denom, extra = lines[0].split()
    denom, extra = int(denom), int(extra)
    require(first == "P" and int(arg) == rank and denom > 0 and extra > 0,
            "rank or margin")
    row = Counter()
    cross = weight(2, 0, (0, 1, 0), False)
    if rank == 4:
        row[ZERO] = 47*denom-extra
        add(row, cross, 16*denom)
        require(1000*extra > 62*denom, "four-plane margin")
    else:
        row[ZERO] = 192*denom-extra
        add(row, cross, 100*denom)
        add(row, weight(2, 0, (1, 1, 0), False), 7*denom)
        require(1000*extra > 271*denom, "two-plane margin")
    h = sha256()
    for line in lines[1:]:
        m, test = form(line.split(), rank, False)
        add(row, test, -m)
        direction_hash(h, test)
    rel = []
    for a in combinations_with_replacement(range(5), 7):
        w = sum(t in (1, 2, 4) for t in a)
        for d, j in product(range(2), repeat=2):
            if not w or (d == 0 and w <= 2) or (d == 1 and rank == 2 and w % 2 == 0):
                rel.append(identity((d, d, j), a, (), rank))
    piv = eliminate(rel, row)
    print("rank", rank, "directions", len(lines)-1, "pivots", piv,
          "sha256", h.hexdigest(), flush=True)


def cubic(which):
    a = (1, 2, 3) if which == "triangle" else (0, 4, 4)
    return {coord((1, 1, 1), a, (0,)*4): 162 if which == "triangle" else 108}


def split_check():
    lines = (FOLDER / "triple.txt").read_text("ascii").splitlines()
    tag, q = lines[0].split()
    q = int(q)
    require(tag == "M" and q > 0, "split scale")
    total = Counter()
    add(total, weight(1, 1), 243*q)
    add(total, weight(0, 2), 243*q)
    add(total, cubic("determinant"), -4*q)
    h = sha256()
    tests = eqs = 0
    for line in lines[1:]:
        f = line.split()
        if f[0] == "E":
            c = tuple(map(int, f[1]))
            a, b = tuple(map(int, f[2][:3])), tuple(map(int, f[2][3:]))
            require(len(b) == 4 and len(c) == 3 and set(c) <= {0, 1} and
                    all(t in range(5) for t in a+b), "word")
            r, s = (sum(t in (1, 2, 4) for t in l) for l in (a, b))
            permissible = r+s == 0 or (c[:2] == (0, 0) and r+s <= 2)
            require(permissible or (c[:2] == (1, 1) and not s and not r % 2),
                    "unavailable compression")
            test, m = identity(c, a, b, 32), int(f[3])
            eqs += 1
        elif f[0] in ("N", "W"):
            test = Counter()
            if f[0] == "N":
                add(test, weight(2, 0, (1, 1, 0)), 1)
                test[ZERO] -= 3
            else:
                add(test, cubic("triangle"), 1)
                add(test, cubic("determinant"), 1)
                test[ZERO] -= 6
            m = int(f[1])
            eqs += 1
        else:
            m, test = form(f, 32, True)
            tests += 1
        direction_hash(h, test)
        add(total, test, m)
    k = total.pop(ZERO)
    u = sum(map(abs, total.values()))
    require(100*k > 5293*q and 200*k < 10587*q and k+u < 53*q and u*100000 < q, "split estimate")
    print("triple", tests, "directions", eqs, "relations", "sha256", h.hexdigest())
    print("intercept", k, "absolute remainder", u, "denominator", q)


if __name__ == "__main__":
    selected = set(sys.argv[1:]) or {"2", "4", "split"}
    require(selected <= {"2", "4", "split"}, "unknown check")
    for rank in (2, 4):
        if str(rank) in selected:
            spin_check(rank)
    if "split" in selected:
        split_check()
