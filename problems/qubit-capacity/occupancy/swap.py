"""Exact small checks of the cloning obstruction. Run with python3 -I -B swap.py."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def choose(x, j):
    return comb(x, j) if x >= 0 else (-1)**j * comb(j-x-1, j)


def grid(m, degree):
    # Direct differences of the discrete Rodrigues formula from Theorem 9.
    def H(i, x):
        return sum((-1)**(i-u)*comb(i, u)*choose(x+u, i)
                   * choose(m-1+i-x-u, i) for u in range(i+1))

    walk = {(0, 0): F(1)}
    table = [[H(i, j-1) for j in range(m+1)] for i in range(degree+1)]
    mass = [F(row[0]**2, sum(x*x for x in row[1:])) for row in table]
    total = sum(mass)
    assert total == prod(F(m+i+1, m-i) for i in range(degree+1)) - 1
    kernel = [sum(a * F(row[j], row[0]) for a, row in zip(mass, table))/total
              for j in range(m+1)]
    assert kernel[0] == 1 and sum(x*x for x in kernel[1:]) == 1/total
    coeff = [F(0)]*(degree+1)
    for i, a in enumerate(mass):
        assert sum(walk.values()) == 1 and min(walk.values()) >= 0
        for (pos, sign), probability in walk.items():
            coeff[abs(pos)] += a*probability/total
        beta = F(i*(m-i), (i+1)*(m+i+1))
        nxt = defaultdict(F)
        for (pos, sign), probability in walk.items():
            for step in (-1, 1):
                nxt[pos+step, step] += probability*(1+step*sign*beta)/2
        walk = nxt
    assert sum(coeff) == 1 and min(coeff) >= 0
    for j in range(m+1):
        t = 1-F(2*j, m+1)
        T = [F(1), t]
        for i in range(2, degree+1):
            T.append(2*t*T[-1]-T[-2])
        assert sum(a*v for a, v in zip(coeff, T)) == kernel[j]
        # The nonzero squared differences in (sine) number j*(m-j).
        square = F(4*(j*(m-j) + j), (m+1)**2)
        assert square == 1-t*t
        U = [F(0), F(1)]  # U[h] = U_{h-1}(t)
        for i in range(2, degree+1):
            U.append(2*t*U[-1]-U[-2])
        for i in range(degree+1):
            u, v = i//2, (i+1)//2
            assert T[i] == T[u]*T[v]-square*U[u]*U[v]
            assert 1 == T[i]**2+square*U[i]**2
            assert T[i] == 2*T[u]*T[v]-T[v-u]
    return total


def clone(bit):
    # Entries of sqrt(6) V in receiver, second receiver, last-qubit order.
    return [(bit, bit, bit, 2), (0, 1, 1-bit, 1), (1, 0, 1-bit, 1)]


def cloner():
    # Project the two environment wires onto every Bell label.
    for a, b in product(range(2), repeat=2):
        for site in (0, 1):
            for u, v in product(range(2), repeat=2):
                def keep(x):
                    return x[1-site], x[2]
                actual = sum(x[3]*y[3] for x in clone(a) for y in clone(b)
                             if x[site] == u and y[site] == v and keep(x) == keep(y))
                assert actual == 4*(a == u and b == v) + (a == b and u == v)
    for flip, phase in product(range(2), repeat=2):
        weight = 3 if not (flip or phase) else 1
        for bit, out in product(range(2), repeat=2):
            c = sum(z*(-1)**(phase*i) for b, i, j, z in clone(bit)
                    if i ^ j == flip and b == out)
            assert c == weight*(-1)**(phase*bit)*(out == bit ^ flip)


def inner(a, b):
    return sum(x*b.get(s, 0) for s, x in a.items())


def swap(a):
    return {(bp, b, c, old, ref): x for (b, bp, c, old, ref), x in a.items()}


def failure(a):
    # The integer matrix 6 G on five sites.
    out = defaultdict(int)
    for (b, bp, c, old, ref), x in a.items():
        out[b, bp, c, old, ref] += 30*x
        for i in range(5):
            p, q, r = (b >> i)&1, (bp >> i)&1, (c >> i)&1
            col = clone(p ^ q ^ r)
            val = sum(z for u, v, w, z in col if (p, q, r) == (u, v, w))
            if val:
                for u, v, w, z in col:
                    out[b ^ ((p ^ u) << i), bp ^ ((q ^ v) << i),
                        c ^ ((r ^ w) << i), old, ref] -= val*z*x
    return {coord: x for coord, x in out.items() if x}


def five_qubits():
    # Unnormalized five-qubit code with ZZZZZ=+1 on its first word.
    code0 = {0: 1}
    for check in ('XZZXI', 'IXZZX', 'XIXZZ', 'ZXIXZ'):
        x, z = (sum(1 << i for i, p in enumerate(check) if p == char)
                for char in 'XZ')
        evolved = {s ^ x: amp*(-1)**((s & z).bit_count()) for s, amp in code0.items()}
        assert not set(code0) & set(evolved)
        code0.update(evolved)
    code = [code0, {s ^ 31: amp for s, amp in code0.items()}]
    errors = [(0, 0)] + [(x << i, z << i) for i in range(5)
                          for x, z in [(1, 0), (0, 1), (1, 1)]]
    basis = {(j, e): {s ^ x: amp*(-1)**((s & z).bit_count())
                      for s, amp in word.items()}
             for j, word in enumerate(code) for e, (x, z) in enumerate(errors)}
    for a, u in basis.items():
        for b, v in basis.items():
            assert inner(u, v) == 16*(a == b)

    # Physical vector, exact code projection, and the spectator construction.
    psi = defaultdict(int)
    for s, amp in code0.items():
        for terms in product(*(clone((s >> i)&1) for i in range(5))):
            b, bp, c = [sum(term[wire] << i for i, term in enumerate(terms))
                        for wire in range(3)]
            psi[b, bp, c, 0, 0] += amp*prod(term[3] for term in terms)
    assert inner(psi, psi) == 16*6**5 and swap(psi) == psi and not failure(psi)
    env = defaultdict(int)
    for (b, bp, c, _, _), amp in psi.items():
        for j, word in enumerate(code):
            env[j, bp, c] += word.get(b, 0)*amp
    a, y = defaultdict(int), defaultdict(int)
    for (j, bp, c), amp in env.items():
        if amp:
            for b, value in code[j].items():
                a[b, bp, c, 0, 0] += amp*value
            for ref, word in enumerate(code):
                for b, value in word.items():
                    y[b, bp, c, j, ref] += amp*value
    # a = 16 P psi.  y has an extra unnormalized Bell pair.
    assert inner(a, a) == 16*inner(a, psi)
    p = F(inner(a, a), 256*inner(psi, psi))
    assert 0 < p < 1 and inner(y, y) == 2*inner(a, a)
    ga, gy = failure(a), failure(y)
    assert inner(gy, y) == 2*inner(ga, a)
    assert inner(gy, gy) == 2*inner(ga, ga)
    assert swap(gy) == failure(swap(y))

    # Check all one-error decoder amplitudes after one power of G.
    for v in (y, gy):
        logical = defaultdict(int)
        for (b, bp, c, old, ref), x in v.items():
            for (j, e), row in basis.items():
                if b in row:
                    logical[j, e, bp, c, old, ref] += row[b]*x
        for (j, e, bp, c, old, ref), x in list(logical.items()):
            if j != ref:
                assert x == 0
            else:
                assert x == logical[1-j, e, bp, c, old, 1-j]

    # On span{y, 6 G y} the swap is squeezed between ±I/2.
    for s in (1, -1):
        def form(v, w):
            return inner(v, w) + 2*s*inner(v, swap(w))
        aa, bb, ab = form(y, y), form(gy, gy), form(y, gy)
        assert aa >= 0 and bb >= 0 and aa*bb >= ab*ab
    return p


if __name__ == '__main__':
    for m in range(1, 20):
        for l in range(m):
            grid(m, l)
    big = grid(103, 40)
    assert big > 10**6
    print('191 discrete kernels with walks and sum-of-squares identities checked exactly.')
    print('For m=103, l=40 the squared grid error bound is', 1/big)
    cloner()
    print('Both clone marginals and the four Pauli labels checked exactly.')
    print('Five-qubit code, failure moments, decoder and swap verified. Hit probability', five_qubits())
