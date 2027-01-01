"""Binary tests of nested seam complexes by direct row elimination and root histories.

The small-period examples test the algebra of the crossing; the periods in the
asymptotic grouped placement are much larger. Run ./run experiments/rectangles.py.
Use --record to replace runs/rectangles.json.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
import hashlib
from itertools import product
import json
from math import prod
from pathlib import Path
import random

HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]


def insist(ok, message):
    if not ok:
        raise ValueError(message)


def indices(v):
    while v:
        b = v & -v
        yield b.bit_length()-1
        v ^= b


def apply(cols, bits):
    y = 0
    for i in indices(bits):
        y ^= cols[i]
    return y


class Elim:
    def __init__(self, cols, relations=True):
        self.table = {}
        self.kernel = []
        for i, x in enumerate(cols):
            m = (1 << i) if relations else 0
            while x:
                k = x.bit_length()-1
                if k not in self.table:
                    self.table[k] = (x, m)
                    break
                v, s = self.table[k]
                x ^= v
                m ^= s
            if not x and m:
                self.kernel.append(m)

    def solve(self, x):
        z = 0
        while x:
            y, c = self.table[x.bit_length()-1]
            x ^= y
            z ^= c
        return z


def rank(cols):
    return len(Elim(cols, False).table)


def trans(cols, n):
    y = [0]*n
    for i, v in enumerate(cols):
        for j in indices(v):
            y[j] ^= 1 << i
    return y


def orthogonal(n, basis):
    return Elim(trans(basis, n)).kernel


def span(generators):
    out = [0]
    for a in generators:
        out.extend([x ^ a for x in out])
    return out


# Each tuple is (alphabet, absorbed subspace generators, transmitted vector,
# transmitted linear functional). Bit i denotes coordinate i of a digit.
PAIR = (4, (15,), 3, 5)
PLUS = (2, (), 3, 1)
MINUS = (2, (3,), 1, 3)


def dual(flag):
    n, absorb, b, l = flag
    return n, tuple(orthogonal(n, [b, *absorb])), l, b


def edge_rules(flag):
    r, absorb, b, _ = flag
    return [b | (b << r)] + [w << move for move in (0, r) for w in absorb]


@lru_cache(None)
def block(flags, seam):
    digits = [t[0] for t in flags]
    count = prod(digits)
    if seam is None:
        return [(1 << j)*(1+(1 << count)) for j in range(count)]
    r = flags[seam][0]
    step = prod(digits[:seam])
    result = []
    for i in range(count):
        if i//step % r == 0:
            for word in edge_rules(flags[seam]):
                result.append(sum(1 << (i+(j % r)*step+(j//r)*count) for j in indices(word)))
    return result


@lru_cache(None)
def vertex(flags, x, y):
    """Represent a corner using four independent side-pair edge spaces."""
    n = prod(t[0] for t in flags)
    mask = (1 << n)-1
    # Faces adjacent to a vertex in order NE, NW, SW, SE. On each oriented
    # edge the first face is the one on its positive-coordinate side.
    sides = [(0, 1), (3, 2), (0, 3), (1, 2)]
    constraints = []
    edge_bases = []
    for (i, j), mark in zip(sides, (x, x, y, y)):
        b = block(flags, mark)
        edge_bases.append(Elim(b))
        for c in orthogonal(2*n, b):
            constraints.append(((c & mask) << (i*n)) ^ ((c >> n) << (j*n)))
    basis = orthogonal(4*n, constraints)
    table = []
    for c in basis:
        edges = []
        for solver, (i, j) in zip(edge_bases, sides):
            p = ((c >> (i*n)) & mask) | (((c >> (j*n)) & mask) << n)
            edges.append(solver.solve(p))
        table.append(edges)
    # This section of the restriction to the corner is used only for
    # redundant checks. Solve one unit coordinate at a time.
    lift = Elim(trans(basis, 4*n))
    return table, [lift.solve(1 << i) for i in range(len(basis))]


def assemble(L, flags, vlines, hlines):
    n = prod(t[0] for t in flags)
    def f(x, y):
        return x % L + L*(y % L)
    face = [0]*(L*L*n)
    extra = [0]*len(face)
    start, centers = {}, []
    qubits = 0
    for y in range(L):
        for x in range(L):
            i = f(x, y)
            for dim, (j, seam) in enumerate(((f(x-1,y),vlines[x]),(f(x,y-1),hlines[y]))):
                start[i,dim] = qubits
                for c in block(flags, seam):
                    for a in indices(c):
                        face[(j if a >= n else i)*n+a % n] ^= 1 << qubits
                    centers.append((x,y))
                    qubits += 1
    stars = []
    for y in range(L):
        for x in range(L):
            i = f(x, y)
            edges = [(i,0),(f(x,y-1),0),(i,1),(f(x-1,y),1)]
            corner = [i,f(x-1,y),f(x-1,y-1),f(x,y-1)]
            table, section = vertex(flags, vlines[x], hlines[y])
            for values, s in zip(table, section, strict=True):
                u = sum(c << start[e] for e,c in zip(edges,values, strict=True))
                stars.append(u)
                for a in indices(s):
                    extra[corner[a//n]*n+a % n] ^= u
    return face, stars, extra, centers


def compact_marks(m, scale, base, left, right):
    def mark(p, u):
        for j in range(m):
            if u % (scale**(j+1)) == p*(scale**j):
                return j
        return None
    L = scale**m*base
    return L, tuple(mark(left,u) for u in range(L)), tuple(mark(right,u) for u in range(L))


def grid_counts(flags, scale, base, left, right, broken=False):
    L, x, y = compact_marks(len(flags), scale, base, left, right)
    if broken:
        y = tuple(None for _ in y)
    face, stars, extra, coords = assemble(L, flags, x, y)
    nq = len(coords)
    F, V = trans(face,nq), trans(stars,nq)
    insist(not any(apply(F, w) for w in stars+extra), "boundary not zero")
    f, v = rank(face), rank(stars)
    insist(rank(stars+extra) == v, "extra sign changed rank")
    logical = nq - f - v
    insist(logical > 2 if broken else logical == 2, "unexpected homology")
    # Check absence of small logicals independently of the rectangle argument.
    # A Pauli on J in a kernel is a stabilizer iff all these dimensions match.
    def supported(J, rows, synd, row_rank):
        m = sum(1 << j for j in J)
        central = len(J) - rank(synd[j] for j in J)
        stabilizers = row_rank - rank(h & ~m for h in rows)
        insist(central >= stabilizers, "stabilizer inclusion")
        return central-stabilizers
    tested, localized = 0, 0
    for i,j in [(0,0),(left,right),(left*scale,right),(left*scale,right*scale)]:
        J = [a for a,(s,t) in enumerate(coords) if (s-i+1)%L < 3 and (t-j+1)%L < 3]
        if L >= 6:
            localized += supported(J,stars,F,v)+supported(J,face,V,f)
            tested += 2
    if not broken:
        insist(not localized, "local logical in intact grid")
    return dict(side=L, sheets=prod(t[0] for t in flags), broken=broken, qubits=nq,
                independent_z=f, independent_x=v, logical_qubits=logical,
                nontrivial_extra=sum(bool(x) for x in extra),
                localized_axes=localized, patch_tests=tested,
                max_z_weight=max(x.bit_count() for x in face),
                max_x_weight=max(x.bit_count() for x in stars+extra),
                max_incidence=max(x.bit_count() for x in trans(stars+extra+face,nq)))


def contraction(c, rng):
    """Quotient test for the explicit four-letter binary flag and its dual.

    The quotient is built from a pair of independent old crossing seams.
    Test the minimum-weight solution from each coset used, never assuming
    a factorization of unobserved Pauli errors across the crossing.
    """
    n, G, b, l = c
    changed = b | (b << n)
    insist(l == 5 or l == 3, "unexpected functional")
    insist(changed in edge_rules(c), "missing transmission")
    R = edge_rules(c)
    insist(set(span(edge_rules(dual(c)))) == set(span(orthogonal(2*n,R))),
           "two sides are not dual")
    s = 2*n
    U = [w << (j*s) for j in range(s) for w in R]
    U += [sum(1 << (i*s+j) for i in indices(w)) for j in range(s) for w in R]
    u = Elim(U)
    # Maximal disjoint masks for the transmitted value. Each annihilates all
    # absorbed words, and is 1 on b. Hence at most one half of the mass is used.
    f1,f2 = l,15^l
    for f in (f1,f2):
        insist(all((f & a).bit_count()%2 == 0 for a in G), "mask not invariant")
        insist((f & b).bit_count()%2 == 1, "wrong logical bit")
    def within(w):
        rebuilt = apply(U, u.solve(w))
        return rebuilt == w
    def witness(row):
        a = apply(row, f1)
        h = apply(row, f2)
        insist(within(a ^ h), "different quotient projections")
        vals = [a, h]
        best = min(vals, key=int.bit_count)
        size = sum(v.bit_count() for v in row)
        insist(2*best.bit_count() <= size, "contraction failed")
        if l == 5:
            # Pair-constant code. The paired rows agree modulo U.
            insist(within(row[0]^row[1]) and within(row[2]^row[3]), "pair relation")
        else:
            insist(within(apply(row, 15)), "even code")
        return best.bit_count()*2 == size and size != 0
    tight = 0
    scans = 0
    local = span(list(G)+[b])
    for j in range(s*s):
        for w in local:
            row = [((w >> i)&1) << j for i in range(n)]
            tight += int(witness(row))
            scans += 1
    for _ in range(512):
        row = [apply(U, rng.getrandbits(len(U))) for i in range(n)]
        for j in range(s*s):
            w = rng.choice(local)
            for i in indices(w):
                row[i] ^= 1 << j
        witness(row)
    return dict(quotient_dimension=s*s-len(u.table), single_column=scans, tight=tight,
                dense_instances=512)


def rank_transfer():
    """Exact rank test for all supports of the binary length-two tensor cube."""
    axes = []
    for i in range(3):
        axes.append([1 << j | 1 << (j ^ (1 << i)) for j in range(8) if not (j >> i) & 1])
    lines = sum(axes, [])
    words = set(span(lines))
    insist(rank(lines) == 7 and len(words) == 128, "line dimension")
    histogram = Counter()
    for M in range(256):
        local = [w for w in lines if not w & ~M]
        a,b = rank(local),rank(w & ~M for w in lines)
        direct = {w for w in words if not w & ~M} == set(span(local))
        insist(direct == (a+b == 7), "inner generation rank test")
        histogram[int(direct)] += 1
    return {"inner_generated":histogram[1], "obstructions":histogram[0]}


def compute():
    rng = random.Random(7894)
    grids = [
        grid_counts((PLUS,MINUS),3,2,1,1),
        grid_counts((PAIR,),18,2,5,2),
        grid_counts((PAIR,PAIR),3,2,1,1),
        grid_counts((PAIR,PAIR),3,2,1,1,True),
    ]
    return dict(sources={HERE.name:hashlib.sha256(HERE.read_bytes()).hexdigest()},
                grids=grids, rank_transfer=rank_transfer(),
                crossing=[contraction(c, rng) for c in (PAIR, dual(PAIR))])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    path = ROOT/"runs"/"rectangles.json"
    result = compute()
    if args.record:
        path.write_text(json.dumps(result, indent=2, allow_nan=False)+"\n")
    else:
        insist(result == json.loads(path.read_text()), "record changed")
    print("Physical and encoded",[(d["qubits"],d["logical_qubits"]) for d in result["grids"]])
    print(result["rank_transfer"], result["crossing"])


if __name__ == "__main__":
    main()
