"""Full computational vectors and a second derivation of every residual coefficient."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tensors import check, Ledger

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
EPSILON = Q(1, 250000000)
NORMS = {
    3: (96, 5, 125000, 129000),
    4: (32, 13, 20200, 30000),
    5: (80, 4, 98500, 114000),
    6: (30, 12, 22000, 36000),
    7: (70, 4, 72200, 132000),
}


def actions(k, kind):
    # The two-copy operators use a factor of two on transposed terms.
    if k == 2:
        return (((1, (0, 1)),), ((2, (1, 0)),), ((6, (0, 1)), (-2, (1, 0))))[kind]
    return (((1, (0, 1, 2)),), ((1, (1, 0, 2)),),
            ((8, (0, 1, 2)), (-3, (1, 0, 2)), (-3, (2, 1, 0)),
             (1, (1, 2, 0)), (1, (2, 0, 1))))[kind]


def cell(R, kind, row, value):
    spin = kind != 0
    for sign, g in actions(R.k, kind):
        table = R.a.table[spin, g]
        a = R.order(bytes(table[i] for i in row[:R.m]))
        for tag, u in R.a.evaluate(row[R.m:], spin, g):
            R.add(a, tag, sign*u*value)


def heavy_test(R, line):
    kind, eig, fixed, antisym, ones, special, weight, *coeff = line
    check(eig in (-1, 3) and weight > 0, "positivity")
    first = (0,)*(fixed-ones) + (3,)*ones
    free = 5-len(first)-2*antisym
    check(free >= 0, "weighted shape")
    A = Counter()
    pos = 0
    last = ((0,), (1, 2), (3,))[special]
    for x in last:
        for n in range(free+1):
            s = first + (1, 2)*antisym + (1,)*(free-n) + (2,)*n + (x,)
            if R.exterior(bytes(R.a.physical.index((t, t)) for t in s)):
                continue
            v = coeff[pos]
            pos += 1
            for flips in product((0, 1), repeat=antisym):
                wedge = sum(((2, 1) if b else (1, 2) for b in flips), ())
                for order in permutations((1,)*(free-n) + (2,)*n):
                    A[first + wedge + order + (x,)] += v*(-1)**sum(flips)
    check(pos == len(coeff), "weighted label conventions")
    last_states = [(0, 1)] if eig == -1 else [(1, 1), (2, -1)]
    norm = 2**antisym * factorial(free) * len(last_states)
    P = {(s + (z,)): c*sign for s, c in A.items() for z, sign in last_states if c}
    # Use the full (unnormalized) direction on seven physical sites.
    for x, a in P.items():
        for y, b in P.items():
            row = bytes(R.a.physical.index((i, j)) for i, j in zip(x, y))
            cell(R, kind, row, Q(a*b*weight, norm))


def weighted(folder):
    R = Ledger(2, 6)
    lines = (folder / "weighted.txt").read_text("ascii").splitlines()
    scale = int(lines[0].split()[1])
    check(scale > 0, "heavy scale")
    for line in lines[1:]:
        tag, *v = line.split()
        if tag == "G":
            heavy_test(R, list(map(int, v)))
        else:
            check(tag == "E", "weighted constraint")
            sel, w, b, c = v
            R.relation(tuple(map(int, sel)), bytes(map(int, w)), bytes([int(b)]), int(c))
    allowed = [i for i in range(64) if i.bit_count() + (i >> 5) in (3, 4)]
    # All ordered pairs of allowed six-bit strings. The unused trace is four.
    for i, j in product(allowed, repeat=2):
        energy = (5-2*(i & 31).bit_count()) * (1-2*(i >> 5))
        bits = ((i >> h & 1)+2*(j >> h & 1) for h in range(6))
        w = R.order(bytes(R.a.physical.index((a, a)) for a in bits))
        R.add(w, bytes(1), -4*scale*(5+4*energy))
    squared, digest = R.checksum()
    check(squared[0] == 0 and sum(squared) < (58074*scale)**2, "weighted norm")
    check((1-(4*58074+40+48)*EPSILON)**2 > 58074**2*EPSILON/15, "weighted gap")
    return digest


def include_trace(R, scale):
    cells = Counter({(): 1})
    # Enumerate seven-or-fewer measured bit triples, counting all orderings.
    for _ in range(R.m):
        more = Counter()
        for w, c in cells.items():
            for x in range(8):
                i = R.a.physical.index((x, x))
                more[tuple(sorted(w+(i,)))] += c
        cells = more
    for w, c in cells.items():
        if not R.exterior(w):
            R.add(bytes(w), bytes(R.u), c*scale*8**R.u)


def triple_bound(R, scale):
    mu, digest = R.checksum()
    L, a, b, c = NORMS[R.m]
    check(all(t < (scale*u)**2 for t, u in zip(mu, (a, b, c))), "layer norm")
    # Round the two square roots up by integer bisection, then compare directly.
    bound = 4*c*EPSILON
    for x in (Q(a*a, 9*L), 2*EPSILON*b*b/(3*L)):
        lo, hi = 0, 10**9
        while hi - lo > 1:
            mid = (lo+hi)//2
            if mid*mid < x * 10**18:
                lo = mid
            else:
                hi = mid
        check(hi*hi >= x*10**18, "upper rounding")
        bound += Q(hi, 10**9)
    check(bound < (1-EPSILON)**3, "layer gap")
    print("upper bound", R.m, bound, flush=True)
    return digest


def layers(folder, exe):
    src = folder / "layers.txt"
    trace = {}
    rel = {}
    for line in src.read_text("ascii").splitlines():
        if line.startswith("M "):
            _, n, s = line.split()
            m = int(n)
            check(m not in trace and int(s) > 0, "layer header")
            trace[m] = int(s)
            rel[m] = []
        if line.startswith("E "):
            _, k, w, d, a = line.split()
            rel[m].append((range(int(k)), bytes.fromhex(w),
                           b"" if d == "-" else bytes(map(int, d)), int(a)))
    codes = {}
    R = None
    with subprocess.Popen([str(exe), str(src)], stdout=subprocess.PIPE,
                          encoding="ascii") as handle:
        try:
            for row in handle.stdout:
                if row.startswith("done "):
                    m = int(row.split()[1])
                    check(R is not None and R.m == m and m not in codes, "cell stream")
                    include_trace(R, trace[m])
                    for line in rel[m]:
                        R.relation(*line)
                    codes[m] = triple_bound(R, trace[m])
                    R = None
                else:
                    m, op, key, value = map(int, row.split())
                    if R is None:
                        R = Ledger(3, m)
                    check(R.m == m and 0 <= key < 20**7, "digit stream")
                    z = [0]*7
                    for i in range(6, -1, -1):
                        key, z[i] = divmod(key, 20)
                    cell(R, op, bytes(z), value)
        finally:
            handle.stdout.close()
        check(handle.wait() == 0, "direct vector expansion")
    check(codes.keys() == NORMS.keys() and not R, "incomplete checks")
    return codes


def compare(folder, exe):
    codes = {2: weighted(folder)}
    codes.update(layers(folder, exe))
    expected = (folder / "residuals.txt").read_text("ascii").splitlines()
    check([codes[k] for k in range(2, 8)] == expected, "coefficient disagreement")
    print("The direct expansion agrees on all six residuals.")


if __name__ == "__main__":
    check(len(sys.argv) == 2, "expected path to the compiled cells program")
    compare(DATA, Path(sys.argv[1]).resolve())
