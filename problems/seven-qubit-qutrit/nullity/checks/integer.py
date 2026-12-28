"""Generate an integer system, obtain pivot choices and have proof.cpp replay them."""

from collections import Counter
from itertools import product
from math import gcd
import ctypes as ct
import array
import hashlib
import sys
import pauli as p
import sieve as g
from pauli import check
from sieve import planes
from cells import J, indices, rowm, sign
from branches import linked

PTR = ct.c_void_p
I = ct.c_longlong
C = ct.c_int
L = None
ledger = []
audit = None


def start(path):
    global L
    check(
        __debug__ and array.array("q").itemsize == ct.sizeof(I) == 8,
        "Python mode and integer width",
    )
    check(sys.byteorder == "little", "receipt byte order")
    L = ct.CDLL(str(path.resolve()))
    L.prepare.argtypes = (PTR, PTR)
    L.prepare.restype = PTR
    L.solve.argtypes = (C, C, C, PTR, PTR, PTR, C)
    L.solve.restype = C
    L.certificate.argtypes = (PTR,)
    L.certificate.restype = PTR
    L.verify.argtypes = (C, C, C, PTR, I, PTR, PTR, I)
    L.verify.restype = C


def rela(k, l, t, Z):
    """For raw matrices M, r_k r_l = c r_{k xor l} across two product factors."""
    if t >= 0:
        for A, B in (p.axes(t), p.axes(t)[::-1]):
            if k in A and l in B:
                return sign((k >> 2) & l)
    return None


def cpp(m):
    B = array.array("q")
    B.extend((m.n, len(m.D)))
    for f in sorted(m.D):
        B.extend((f, len(m.A[f])))
        for g0 in sorted(m.A[f]):
            B.append(g0)
            if f > g0:
                continue
            B.append(m.offset.get(f ^ g0, 0))
            for u, v in indices:
                z = m.ids.get((f, g0, u, v), ())
                B.append(len(z))
                for j, h in z:
                    B.extend((j, h))
    E = [(h, z, k) for h, W in g.data(m.key).items() for z, k in W]
    E.extend((0, z, k) for k, W in m.R.items() for z, h in W)
    B.append(len(E))
    for e in E:
        B.extend(e)
    B.append(len(m.Z))
    B.extend(sorted(m.Z))
    for k, l in product(range(16), repeat=2):
        a = rela(k, l, m.t, m.Z)
        B.append(2 if a is None else a)
    B.append(8000001)
    sizes = (ct.c_longlong * 2)()
    pointer = L.prepare(B.buffer_info()[0], sizes)
    out = array.array("q")
    out.frombytes(ct.string_at(pointer, sizes[1] * 8))
    return int(sizes[0]), out


def serialize(buf, row):
    if hasattr(row, "items"):
        row = sorted((i, v) for i, v in row.items() if v)
    buf.append(len(row))
    for i, x in row:
        assert abs(x) <= 1 << 55 and 0 <= i
        buf.append(i)
        buf.append(x)


def ds(m, n, X, V, tests, sq=(), steps=2, method=5):
    check(m.n > 0, "nonempty integer problem")
    buf = array.array("q")
    for j in sorted(V):
        buf.extend([1, j, 1])
    buf.extend(X)
    for line in tests:
        serialize(buf, line)
    buf.append(len(m.d))
    for h, q in m.d.items():
        buf.extend((m.offset[h], q))
    buf.extend([method, len(sq)])
    for h, w in sq:
        buf.extend((m.offset[h], m.d[h]))
        serialize(buf, w)
    buf.append(7113)
    ne = n + len(V)
    nt = len(tests)
    info = (I * 6)()
    ok = (C * nt)()
    data = buf.buffer_info()[0]
    digest = hashlib.sha256(buf).hexdigest()
    code = L.solve(m.n, ne, nt, data, ok, info, steps)
    check(code == 0 and digest == hashlib.sha256(buf).hexdigest(), "solver input")
    size = I()
    ptr = L.certificate(ct.byref(size))
    check(
        L.verify(m.n, ne, nt, data, len(buf), ok, ptr, size.value) == 1,
        "independent integer replay",
    )
    ledger.append([m.n, ne, nt, method, digest, info[1], info[4], size.value, list(ok).count(1)])
    return list(ok), list(info)


def controls():
    """A missing equation, a fake goal and a false PSD claim must all be rejected."""
    # G is two by two. Its off-diagonal vanishes if its upper left entry does.
    src = array.array("q", [1, 0, 1, 1, 1, 1, 1, 0, 2])
    ok = (C * 1)(1)

    def test(seq):
        Ls = array.array("q", seq)
        return L.verify(3, 1, 1, src.buffer_info()[0], len(src), ok, Ls.buffer_info()[0], len(Ls))

    a = [0, 0, -2, 0, 1, 0, 1, -3, 1, 1]
    check(test(a) == 1 and test([0, 0]) == 0 and test(a[2:]) == 0, "positive direction control")
    check(
        test([0, 1]) == 0 and test([0, 0, -2, 0, 1, 1, 1, -3, 1, 1]) == 0, "pivot and PSD controls"
    )
    src[1] = 2
    check(test(a) == 0, "input mutation")


def pairset(m):
    D = {}
    for ab, M in m.basis.items():
        h = ab[0] ^ ab[1]
        i = m.ofs[ab]
        for k in range(i, i + len(M[0])):
            D[h, k] = ab
    return D


def prune(m, live, own):
    if not live:
        return set()
    return {
        rowm(m, h, i, j)
        for h, n in m.d.items()
        for j in range(n)
        for i in range(j + 1)
        if own[h, i] in live and own[h, j] in live and linked(own[h, i], own[h, j], live)
    }


def observe(m):
    tests = {}
    # Trace of one block pair, nonnegative.
    for f, h in m.basis:
        C = Counter()
        for u, v in indices:
            m.add(C, f, h, u, v, f, h, u, v)
        tests["pair", f, h] = C
    # Trace of all the minors incident to one cell, weighted by a squared mean.
    # Use one actual low representative. Global signs cancel.
    for f in m.D:
        whole = Counter()
        for k, L in m.R.items():
            if k in m.Z:
                continue
            z, _ = L[0]
            x = k & 3
            t = k >> 2
            C = Counter()
            for r in m.A[f]:
                for u, v in indices:
                    # eta^* M^T eta * E on second physical row.
                    m.add(C, f, r, u, v, f, r, u, v ^ x, sign(t & u) * sign(z & r))
            if k in m.N:
                tests["mean", f, k] = C
            whole.update(C)
        tests["total", f, 0] = whole
    for k in m.R:
        if k in m.Z:
            continue
        if k not in m.N:
            continue
        C = Counter()
        for f in m.D:
            C.update(tests["mean", f, k])
        tests["allmean", 0, k] = C
    tests["trace", 0, 0] = m.trace()
    return tests


def square(m, h, row):
    D = Counter()
    for i, c in row:
        for j, d in row:
            D[rowm(m, h, i, j)] += c * d
    return D


def checkvec(m):
    Q = observe(m)
    eq = set()
    for f, h in m.basis:
        for i, j in sorted({(f, h), (h, f)}):
            D = m.C[i]
            for k in range(16):
                x, z = k & 3, k >> 2
                v = Counter()
                for u in J:
                    for t, n in m.ids[i, j, u, x]:
                        v[t] += sign(z & u) * n
                w = tuple(sorted((a, b) for a, b in v.items() if b))
                required = (D != None and not p.trans(k ^ D) and (k ^ D) != m.t) or p.full(
                    set(m.B[i]) | {k}, m.t, m.Z
                )
                if required:
                    Q["q", f, h, i, k] = square(m, i ^ j, w)
                if len(w) > 1:
                    d = gcd(*(z0 for a, z0 in w)) * (1 if w[0][1] > 0 else -1)
                    w = tuple((a, z0 // d) for a, z0 in w)
                    eq.add((i ^ j, w))
                if D != None and k ^ D in m.N:
                    # Partial transposition of the reference register.
                    out = Counter()
                    for u, t in indices:
                        b = u ^ t ^ x
                        m.add(out, i, j, u, b, i, j, t, b, sign(z & (u ^ t)))
                    Q["r", f, h, i, k] = out
    return Q, sorted(eq)


def eliminate(m, method=-1):
    if not m.n:
        return [], [], "empty"
    live = set(m.basis)
    own = pairset(m)
    n, X = cpp(m)
    Q, sq = checkvec(m) if method >= 0 else (observe(m), ())
    if audit is not None:
        audit(m, n, X, Q, sq)
    rounds = []
    while live:
        valid = prune(m, live, own)
        if not valid:
            return [], rounds, "empty"
        ok, stat = ds(
            m, n, X, set(range(m.n)) - valid, list(Q.values()), sq, 2 if method >= 0 else 4, method
        )
        dead = {j for j, c in zip(Q, ok) if c == 1}
        badcells = {w[1] for w in dead if w[0] in ("mean", "total")}
        badpairs = {(w[1], w[2]) for w in dead if w[0] in ("pair", "q", "r")}
        P = {x for x in live if x not in badpairs and not set(x) & badcells}
        rounds.append([len(valid), *stat, len(P)])
        if any(x[0] in ("allmean", "trace") for x in dead):
            return [], rounds, "trace"
        if not P:
            return [], rounds, "exhaust"
        if g.width(set().union(*P), g.context(m.key)[2]) not in ("open", "shared"):
            return [], rounds, "width"
        Xo = g.context(m.key)[0]
        if any(not any(q in planes(Xo[f]) for f in set().union(*P)) for q in m.active):
            return [], rounds, "branch"
        if P == live:
            return sorted(P), rounds, "open"
        live = P
    return [], rounds, "none"
