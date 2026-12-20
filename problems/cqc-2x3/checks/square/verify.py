"""A torus Gram certificate for two qutrit bases. Uses only integer arithmetic."""
from collections import defaultdict
from itertools import combinations, permutations, product
import json
from pathlib import Path


def check(p, message):
    if not p:
        raise ArithmeticError(message)


# Two sets of monomials, each indexed by a subset of the six phases.
subsets = tuple(combinations(range(6), 2)) + tuple(combinations(range(6), 3))
cells = tuple(product(range(3), repeat=2))
slots = tuple(product(subsets, cells))
index = {v: k for k, v in enumerate(slots)}
n = len(slots)
perms = tuple(permutations(range(3)))


def action(p, q, swap=False):
    order = tuple(p) + tuple(v+3 for v in q)
    def perm(j):
        return (order[j]+3) % 6 if swap else order[j]
    return [index[tuple(sorted(map(perm, S))), (q[j], p[i]) if swap else (p[i], q[j])]
            for S, (i, j) in slots]


def expand(numbers, symmetric):
    group = [action(p, q, flip) for p, q in product(perms, repeat=2)
             for flip in range(2 if symmetric else 1)]
    h = [[None]*n for _ in range(n)]
    t = 0
    for i in range(n):
        for j in range(i, n):
            if h[i][j] is not None:
                continue
            val = numbers[t]
            t += 1
            for g in group:
                p, q = g[i], g[j]
                check(h[p][q] in (None, val), "inconsistent orbit")
                h[p][q] = h[q][p] = val
    check(t == len(numbers), "number of orbits")
    return h


def six(axis, left, right):
    # The action of J on the phase point basis, multiplied by six.
    a, b = left
    c, d = right
    if axis >= 3:
        a, b, c, d, axis = b, a, d, c, axis-3
    if a != c:
        return 0
    if a == axis:
        return 2
    return 3*int(b == d)-1


def polynomial(h, den, a, b):
    blocks = defaultdict(lambda: defaultdict(int))
    for i, (mu, p) in enumerate(slots):
        for j, (nu, q) in enumerate(slots):
            if len(mu) > len(nu):
                continue
            # Term conj(z_mu) z_nu.
            e = tuple(int(k in nu)-int(k in mu) for k in range(6))
            blocks[len(mu), len(nu), e][p, q] += h[i][j]
    for (l, r, e), B in blocks.items():
        if l == r:
            ref = 0
            if not any(e):
                ref = 2*(3*a*a+2*a*b+3*b*b) if l == 2 else 6
            for p, q in product(cells, repeat=2):
                check(6*B[p, q] == den*ref*int(p == q), "diagonal coefficient")
        else:
            k = e.index(1) if sum(abs(t) for t in e) == 1 else -1
            diag = set()
            for p, q in product(cells, repeat=2):
                v = 6*B[p, q]
                if k >= 0:
                    v += den*(a if k < 3 else b)*six(k, p, q)
                if p != q:
                    check(not v, "mixed coefficient")
                else:
                    diag.add(v)
            check(len(diag) == 1, "scalar residual")
    print(len(blocks), "matrix coefficients checked")


def pivots(rows):
    # Fraction-free elimination for a symmetric positive semidefinite matrix.
    ids = list(range(len(rows)))
    check(all(row[j] == rows[j][i] for i, row in enumerate(rows) for j in ids), "symmetry")
    d = 1
    ans = []
    while ids:
        a = ids[0]
        p = rows[a][a]
        check(p >= 0, "negative pivot")
        ids = ids[1:]
        if p == 0:
            check(all(rows[a][i] == 0 for i in ids), "zero diagonal")
            continue
        ans.append(a)
        for k, i in enumerate(ids):
            u = rows[i][a]
            for j in ids[k:]:
                v, r = divmod(p*rows[i][j]-u*rows[a][j], d)
                check(not r, "fraction-free division")
                rows[j][i] = rows[i][j] = v
        d = p
    return ans


def sector(m, minus):
    # Six times one of four orthogonal projections for the permutation action.
    seq = ((1, 1, 1), (2, -1, -1))[m]
    return tuple((u, seq[u % 3]*(-1 if minus and u >= 3 else 1)) for u in range(6))


def prove_psd(h):
    # Powers of a three-cycle followed by the powers times a reflection.
    g = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    g += [(p[0], p[2], p[1]) for p in g]
    actions = {(i, j): action(g[i], g[j]) for i, j in product(range(6), repeat=2)}
    for key in [(0, 1), (0, 3), (1, 0), (3, 0)]:
        s = actions[key]
        check(all(h[s[i]][s[j]] == h[i][j] for i in range(n) for j in range(n)),
              "permutation invariance")
    dims, ranks = [], []
    parts = [sector(i, j) for i, j in product(range(2), repeat=2)]
    for left, right in product(parts, repeat=2):
        terms = [(actions[u, v], a*b) for u, a in left for v, b in right]
        P = [[0]*n for _ in range(n)]
        for k in range(n):
            for s, w in terms:
                P[k][s[k]] += w
        # Distinct orbits on slots give disjoint coordinate supports.
        seen = set()
        cols = []
        for k in range(n):
            if k not in seen:
                orbit = sorted({g[k] for g, _ in terms})
                seen.update(orbit)
                L = [[P[i][j] for j in orbit] for i in orbit]
                cols.extend(orbit[j] for j in pivots(L))
        check(sum(P[i][i] for i in range(n)) == 36*len(cols), "projection rank")
        dims.append(len(cols))
        # P is symmetric and commutes with h, so P h P = 36 h P.
        A = [[sum(h[i][s[j]]*w for s, w in terms) for j in cols] for i in cols]
        ranks.append(len(pivots(A)))
    check(sum(dims) == n, "incomplete decomposition")
    print("dimensions", *dims, "\nranks", *ranks, "\ntotal rank", sum(ranks))
    return sum(ranks)


def verify(path, expected):
    a, b, den, entries = json.loads(Path(path).read_text())
    check(all(type(v) is int for v in [a, b, den]+entries), "integers")
    check((a, b) == expected and den > 0, "prescribed weights and positive denominator")
    print("weights", a, b, "orbits", len(entries), flush=True)
    h = expand(entries, a == b)
    polynomial(h, den, a, b)
    rank = prove_psd(h)
    check(rank == 297, "kernel dimension")


if __name__ == "__main__":
    for weights in [(1, 1), (5, 2)]:
        verify(Path(__file__).with_name("gram_%d_%d.json" % weights), weights)
