#!/usr/bin/env python3
"""Independent finite checks of the signed incidence model in permutations.tex.

Run with python3 -IB checks/permutations.py. Only the standard library is used.
A local permutation lists the output addresses, in order of the input addresses.
"""
from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction as F
from pathlib import Path
from random import Random
from runpy import run_path

FOUR = range(4)


def sign(r, p):
    return 1 - 2*((r & p).bit_count() % 2)


def unpack(i, n):
    qp, f = divmod(i, n)
    q, p = divmod(qp, 4)
    return q, p, f


def pack(q, p, f, n):
    return (4*q+p)*n+f


def effective(label, n, r, mask):
    q, p, f = unpack(label, n)
    # Keep both bits unchanged on each inactive slot.
    return sign(r & mask, p), (q ^ (r & mask), p & (3-mask), f)


def frame(ga, gb, x):
    """Return the one sign and the one column in each row, in R,A,B order."""
    assert 0 <= x <= 3
    for g in (ga, gb):
        assert len(g) and len(g) % 16 == 0 and sorted(g) == list(range(len(g)))
    out = []
    labels = {}
    for r, a, b in product(FOUR, ga, gb):
        s, u = effective(a, len(ga)//16, r, 3-x)
        t, v = effective(b, len(gb)//16, r, x)
        out.append((s*t, labels.setdefault((u, v), len(labels))))
    assert len(labels) == len(ga)*len(gb)//4
    assert set(Counter(j for h, j in out).values()) == {16}
    return out


def column(table, v):
    out = [0]*(len(table)//16)
    for (h, j), t in zip(table, v, strict=True):
        out[j] += h*t
    return out


def apply(table, v):
    tmp = column(table, v)
    return [h*tmp[j] for h, j in table]


def decoder(g):
    """Twice the real two-output gate. Both wires are decoded."""
    n = len(g)//16
    D = [[0]*len(g) for _ in g]
    for a, addr in enumerate(g):
        q, p, f = unpack(addr, n)
        for r in FOUR:
            D[(4*r+(q^r))*n+f][a] = sign(r, p)
    for i, v in enumerate(D):
        used = [(j, a) for j, a in enumerate(v) if a]
        assert len(used) == 4
        for j, w in enumerate(D):
            assert sum(a*w[k] for k, a in used) == 4*(i == j)
    return D


def gate_test():
    """Compare the full gate, Bell contractions and adjoints with the frames."""
    rng = Random(5433)
    for N, M in [(16, 16), (32, 16), (16, 48)]:
        v = [rng.randrange(-20, 21) for _ in range(4*N*M)]
        for x in FOUR:
            a = rng.sample(range(N), N)
            b = rng.sample(range(M), M)
            D, E = decoder(a), decoder(b)
            terms = []
            for u, w in product(range(N), range(M)):
                r = ((u//(N//4)) & (3-x)) | ((w//(M//4)) & x)
                hidden = ((u//(N//4)) & x) | ((w//(M//4)) & (3-x))
                key = (hidden, u % (N//4), w % (M//4))
                for i, di in enumerate(D[u]):
                    if not di:
                        continue
                    for j, ej in enumerate(E[w]):
                        if ej:
                            terms.append((key, (r*N+i)*M+j, di*ej))
            z = defaultdict(int)
            for k, i, h in terms:
                z[k] += h*v[i]
            physical = [0]*len(v)
            for k, i, h in terms:
                physical[i] += h*z[k]
            # Each decoder is twice the gate. There are two gates and
            # two normalized Bell insertions, so the physical divisor is 64.
            implicit = apply(frame(a, b, x), v)
            assert physical == [4*t for t in implicit]
            if x == 1:
                assert physical != [4*t for t in apply(frame(a, b, 2), v)]
    print("Twelve full Bell projections agree, including unequal local dimensions.")


def block_obstruction():
    # In address order 4*r+u, test r_1 = 0 after changing to
    # endpoint coordinates. Every matrix here is integral.
    I = list(range(16))
    P = I.copy()
    P[0], P[5] = 5, 0
    B, C = decoder(I), decoder(P)
    # U = B_1 P B_1^T. The following array equals 4 U.
    U = [[sum(t*w for t, w in zip(u, v, strict=True)) for v in B] for u in C]
    # [U^T P U,Q]_{04} has an extra factor Q_44-Q_00 = -1.
    assert -sum(U[i][0]*U[i][4] for i in range(8)) == 4
    print("Commutator entry in endpoint coordinates is 1/4.")


def grid_test():
    """Dense Walsh gates on a tight frame, and a rational rotation on the sign grid."""
    W = tuple(tuple(sign(a, b) for b in FOUR) for a in FOUR)   # 2 Walsh
    J = ((0, -1, 0, 0), (1, 0, 0, 0), (0, 0, 0, -1), (0, 0, 1, 0))
    I = tuple(tuple(int(a == b) for b in FOUR) for a in FOUR)
    signs = tuple(product([-1, 1], repeat=4))
    frame4 = tuple(tuple(h*2*t for t in a) for a in I for h in [1, -1])
    frame4 += tuple(tuple(h*t for t in a) for a in W for h in [1, -1])
    assert len(set(frame4)) == 16

    def run(points, U, denom):
        n = len(points)
        for i, j in product(FOUR, repeat=2):
            assert sum(g[i]*g[j] for g in points) == n*(i == j)
        p = [None]*(16*n)
        for q, z, g in product(FOUR, FOUR, range(n)):
            h = [sign(z, r)*points[g][r ^ q] for r in FOUR]
            u = tuple(sum(t*b for t, b in zip(h, c, strict=True))
                      for c in zip(*U, strict=True))
            assert not any(a % denom for a in u)
            source = points.index(tuple(a//denom for a in u))
            p[pack(q, z, source, n)] = pack(q, z, g, n)
        assert sorted(p) == list(range(16*n))
        D = decoder(p)
        Y = []
        for j, d in enumerate(D):
            r, v, g = unpack(j, n)
            a = tuple(sum(t*points[h % n][i] for h, t in enumerate(d)) for i in FOUR)
            assert all(denom*a[i] == 4*points[g][v]*U[r][i] for i in FOUR)
            Y.append(a)
        return Y

    run(frame4, W, 2)
    F0, F1 = run(signs, I, 1), run(signs, J, 1)
    # A 3-4-5 rotation, reproduced at amplitude factor 5/7 by the
    # mean over whole permutations with probabilities 3/7 and 4/7.
    for j in range(16*len(signs)):
        r, v, g = unpack(j, len(signs))
        for i in FOUR:
            assert 3*F0[j][i]+4*F1[j][i] == 4*signs[g][v]*(3*I[r][i]+4*J[r][i])
    assert any(F0[j] != F1[j] for j in range(len(F0)))
    print("Dense Walsh transport and the scaled 3-4-5 rotation agree.")


def arithmetic():
    lo, hi = F(36788, 1000), F(36797, 1000)
    t = lo/4
    assert 9 < t and t**3-14*t**2+47*t-26 < 0
    assert 64*F(574950002, 10**9) < hi < 37
    for j in range(1, 8):
        d = min(max(0, i-hi*j, lo*j-i) for i in range(36*j, 37*j+1))
        assert d > F(1, 16*j)
    assert 64*37*256 == 606208 and 8**2 >= 61 and 15**2 > 61
    assert (74-64*F(574950002, 10**9))*lo-1368 > F(60, 99)
    assert all((i-36)*(i-38) >= -(i == 37) for i in range(-64, 65))
    print("Denominator, parity and amplitude constants verified.")


def embed_cube():
    """The first computational address is preserved in each memory sector."""
    j = []
    for i in range(32):
        q, p, f = unpack(i, 2)
        j.append((sign(q, p), 2*q+f))
    return j


def lift_perm(gate, j):
    pool = defaultdict(list)
    for i, key in enumerate(j):
        pool[key].append(i)
    out = [pool[h, gate[u]].pop() for h, u in j]
    assert sorted(out) == list(range(32))
    for i, target in enumerate(out):
        assert j[target] == (j[i][0], gate[j[i][1]])
    D = decoder(out)
    for u in range(32):
        for a in range(8):
            z = sum(s*w*(b == a) for s, (w, b) in zip(D[u], j, strict=True))
            q, f = divmod(gate[a], 2)
            assert z == 4*(u == 8*q+f)
    return out


def cubic_test(base):
    """Exact eigenvector identity in the cubic field, on every row."""
    e = run_path(str(base/'score.py'))
    g = (0, 1, 2, 4, 7, 5, 6, 3)
    psi = e['make_state']()
    assert sum(any(v) for v in psi) == 22
    h = tuple(e['swap'](g[e['swap'](i)]) for i in range(8))
    fwd = e['forward']
    J = embed_cube()
    e0 = list(range(32))
    p = [e0, lift_perm(fwd(g), J), lift_perm(fwd(h), J), e0]
    assert p[0] == p[3] == list(range(32))
    rows = [frame(p[x], p[3-x], x) for x in FOUR]
    V = [e['scale'](u*v, psi[(8*r+a)*8+b])
         for r, (u, a), (v, b) in product(FOUR, J, J)]
    assert e['mass'](V) == e['scale'](16, e['mass'](psi))
    T = list(zip(*V, strict=True))
    R = [list(map(sum, zip(*(apply(f, a) for f in rows), strict=True))) for a in T]
    assert list(zip(*R, strict=True)) == [e['mul']((16, 4, 0), p) for p in V]
    assert any(z for row in R for z in row)
    wrong = [frame(p[x], p[x], x) for x in FOUR]
    trial = [list(map(sum, zip(*(apply(f, a) for f in wrong), strict=True))) for a in T]
    assert sum(i != j for i, j in zip(zip(*trial), zip(*R), strict=True)) == 480
    print("Same gate on both players fails 480 rows.")
    print("All", len(V), "rows satisfy MM* v = 4τ v. The matrix has",
          sum(len(f)//16 for f in rows), "columns.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O")
    gate_test()
    arithmetic()
    grid_test()
    block_obstruction()
    cubic_test(Path(__file__).resolve().parent)
