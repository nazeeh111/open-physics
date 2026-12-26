"""Numerical checks for finite word rounding. Requires NumPy.

Both families use actual word spaces. All norm and moment assertions in the
paper have separate proofs. Run this as a regression test, without -O.
"""
import numpy as np
from itertools import product
from math import pi, sin

I, X, Y, Z = (np.array(a, dtype=complex) for a in
              ([[1, 0], [0, 1]], [[0, 1], [1, 0]],
               [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]))
e01 = np.array([[0, 1], [0, 0]], dtype=complex)
PAULI = (I, X, Y, Z)
P0 = (I+Z)/2


def adj(a):
    return a.conj().T


def norm(a):
    return np.linalg.norm(a, 2)


def near(a, b):
    assert np.max(np.abs(a-b)) < 3e-11, (np.shape(a), np.max(np.abs(a-b)))


def comm(a, b):
    return a@b-b@a


def turn(h):
    near(h, adj(h))
    v, u = np.linalg.eigh(h)
    return (u*np.exp(0.5j*pi*v))@adj(u)


def bit_swap(points, axis):
    # Restricted to one Cartesian cell. An incomplete pair gives +1.
    n = len(points)
    m = np.zeros((n, n))
    for i, a in enumerate(points):
        b = list(a)
        b[axis] ^= 1
        j = points.index(tuple(b)) if tuple(b) in points else i
        m[i, j] = 1
    near(m@m, np.eye(n))
    return m


def readout(s, weights, target):
    f = np.diag(np.repeat(weights, 2))
    u = turn((f@s+s@f)/2)
    return adj(u) @ np.kron(np.eye(len(weights)), target) @ u


def lattice(N=9, k=2):
    # Word ball of two alternating matchings on each copy of the line.
    assert 2 <= k <= N-2
    r = N-1-k
    raw = rounded = abrupt = 0.
    start = range(-N-1, N+1)
    for i, j in product(start, repeat=2):
        cell = [(x, y) for x, y in product(range(2), repeat=2)
                if abs(i+x)+abs(j+y) <= N]
        if not cell:
            continue
        depth = np.array([abs(i+x)+abs(j+y) for x, y in cell])
        n = len(cell)
        a = (np.eye(n)+bit_swap(cell, 0))/2
        b = (np.eye(n)+bit_swap(cell, 1))/2
        s = np.kron(a, I) + np.kron(np.eye(n)-a, X)
        flat = np.clip((N-1-depth)/r, 0., 1.)
        t = readout(s, flat, P0)
        bad = readout(s, (depth <= N-2)*1., P0)
        near(t@t, t)
        near(t, adj(t))
        new = norm(comm(t, np.kron(b, I)))
        raw = max(raw, norm(comm(a, b)))
        rounded = max(rounded, new)
        abrupt = max(abrupt, norm(comm(bad, np.kron(b, I))))
        for z in np.where(depth < k)[0]:
            near(t[:, 2*z], np.kron(a[:, z], I[:, 0]))
        if (i, j) == (k, 0):
            assert len(cell) == 4
            near(new, .5*sin(pi/(2*r)))
            # Test a non-Hermitian matrix unit, on a complete cell.
            swap = sum(np.kron(np.kron(m, I), m)/2 for m in PAULI)
            z0 = readout(swap, flat, Z)
            x0 = readout(swap, flat, X)
            near(z0@x0, 1j*readout(swap, flat, Y))
            pair = np.kron(np.kron(I, e01), I)
            near(norm(comm(z0, pair)), 2*sin(pi/(2*r)))
            assert norm(comm(z0, pair)) <= pi/r+1e-12
    assert rounded <= pi/(4*r)+1e-12
    if N >= k+6:
        assert min(raw, abrupt) > pi/(4*r)
    print("Lattice", N, k, "original, abrupt, averaged, bound",
          raw, abrupt, rounded, pi/(4*r))


def cycle(n):
    # The R_i,T Bell factor, the Bob endpoint, and fixed spectators are
    # suppressed. The position and new flag carry the nontrivial action.
    s = 2*n+2
    length = 2*s
    ident = np.eye(length, dtype=complex)
    j = np.arange(length)
    p = [np.roll(ident, h, axis=0) for h in (0, 1)]
    algebras = [[u@np.kron(np.eye(s), a)@u.T for a in PAULI] for u in p]
    shift = np.roll(ident, s, axis=0)
    for c in algebras:
        near(c[1]@c[2], 1j*c[3])
        for a in c:
            near(comm(a, shift), 0)
    # Every word through length 2n has equal diagonal terms, no cross term.
    # Verify by tracking all reached basis vectors from the two seeds.
    reach = [{0}, {s}]
    for h in range(2*n+1):
        for i, seed in enumerate((0, s)):
            dist = np.minimum((j-seed) % length, (seed-j) % length)
            assert reach[i] == set(np.where(dist <= h)[0])
            assert s-seed not in reach[i]
        if h <= n:
            assert reach[0].isdisjoint(reach[1])
        for i in range(2):
            reach[i] = {u for v in reach[i] for c in algebras for a in c
                        for u in np.flatnonzero(a[:, v])}
    d = 2*length
    skew = np.zeros((d, d))
    filt = np.zeros(d)
    for offset in range(-n, n+1):
        v, w = 2*(s+offset), 2*(offset % length)+1
        skew[w, v], skew[v, w] = 1, -1
        filt[v] = filt[w] = 1-abs(offset)/n
    u = turn(-1j*skew*filt)
    old = (np.kron(I[:, 0], np.eye(d)[:, 0]) +
           np.kron(I[:, 1], np.eye(d)[:, 2*s]))/np.sqrt(2)
    new = np.kron(I, u) @ old
    bell = (np.kron(I[:, 0], np.eye(d)[:, 0]) +
            np.kron(I[:, 1], np.eye(d)[:, 1]))/np.sqrt(2)
    near(new, bell)
    b = [adj(u) @ np.kron(ident, a) @ u for a in PAULI]
    near(b[1]@b[2], 1j*b[3])
    near(sum(np.kron(a.conj(), x) @ old for a, x in zip(PAULI, b))/4, old)
    costs = [norm(comm(np.kron(a, I), z)) for c in algebras
             for a in c[1:] for z in b[1:]]
    assert max(costs) <= pi/n+1e-12
    zcost = norm(comm(np.kron(algebras[0][1], I), b[3]))
    near(zcost, 2*sin(pi/(2*n)))
    print("Cycle", n, "Z, maximum over Pauli pairs, bound", zcost, max(costs), pi/n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for orders in [(5, 2), (9, 2), (13, 4)]:
        lattice(*orders)
    for i in (1, 2, 6, 12):
        cycle(i)
