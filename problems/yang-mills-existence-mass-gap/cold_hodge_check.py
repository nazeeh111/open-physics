"""Exact finite Wilson checks for pinning and the directionwise Gaussian split."""
from fractions import Fraction as Q
from itertools import product
from random import Random

dirs = tuple(range(4))
zero = (0, 0, 0)
basis = tuple(tuple(int(i == j) for i in range(3)) for j in range(3))


def add(u, v):
    return tuple(x+y for x, y in zip(u, v))


def neg(u):
    return tuple(-x for x in u)


def sub(u, v):
    return add(u, neg(v))


def sq(u):
    return sum(x*x for x in u)


def cross(u, v):
    return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])


def adj(p, u):
    return tuple(u[abs(i)-1]*(1 if i > 0 else -1) for i in p)


def rev(p, u):
    out = [0]*3
    for i, x in zip(p, u):
        out[abs(i)-1] = x if i > 0 else -x
    return tuple(out)


class Slab:
    def __init__(self, H, R, n, rng):
        self.n = n
        self.dims = (H, H, R)
        self.sites = list(product(range(H), range(H), range(R), range(n+1)))
        self.active = [v for v in self.sites if 0 < v[-1] < n]
        self.edges = [(v, i) for v in self.sites for i in dirs if i < 3 or v[-1] < n]
        rotations = ((1, 2, 3), (1, -3, 2), (-2, 1, 3), (2, 3, 1), (3, -2, 1))
        self.g = {e: rng.choice(rotations) for e in self.edges}
        self.X = {(v, i): tuple(rng.randrange(-3, 4) for _ in range(3))
                  if i == 3 or 0 < v[-1] < n else zero for v, i in self.edges}

    def shift(self, v, i):
        z = list(v)
        z[i] += 1
        if i < 3:
            z[i] %= self.dims[i]
        return tuple(z)

    def sign_average(self):
        # Exact trial sum, including the two exterior time-link terms.
        trial = 0
        outside = 0
        for v, i in self.edges:
            if i == 3 and v[-1] in (0, self.n-1):
                outside += sq(self.X[v, i])
            for j in dirs:
                w = self.shift(v, j)
                if (w, i) in self.X:
                    trial += sq(sub(self.X[v, i], adj(self.g[v, j], self.X[w, i])))
        total = 0
        failed = 0
        for signs in product((-1, 1), repeat=4):
            z = {(v, i): (x if signs[i] > 0 else neg(x)) for (v, i), x in self.X.items()}
            div = {v: zero for v in self.sites}
            cost = 0
            for v, i in self.edges:
                w = self.shift(v, i)
                div[v] = add(div[v], z[v, i])
                div[w] = sub(div[w], rev(self.g[v, i], z[v, i]))
                for j in range(i):
                    if (w, j) not in z:
                        continue
                    u = self.shift(v, j)
                    left = add(z[v, i], adj(self.g[v, i], z[w, j]))
                    right = add(z[v, j], adj(self.g[v, j], z[u, i]))
                    cost += sq(sub(left, right))
            cost += sum(sq(div[v]) for v in self.active)
            total += cost
            failed += int(cost != trial)
        assert total == 16*trial
        assert outside > 0 and total != 16*(trial+outside)
        return failed, outside

    def pin(self, omit):
        variables = [(v, b) for v in self.active[omit:] for b in basis]
        m = len(variables)
        # L=d*d and R=2d*E_1 at a nonflat background.
        L = [[0]*m for _ in range(m)]
        R = [[0]*m for _ in range(m)]
        for v, i in self.edges:
            w = self.shift(v, i)
            for j, (a, x) in enumerate(variables):
                if a not in (v, w):
                    continue
                s = (x if a == v else zero)
                t = adj(self.g[v, i], x if a == w else zero)
                d = sub(s, t)
                e = neg(cross(self.X[v, i], add(s, t)))
                for k, (c, y) in enumerate(variables):
                    if c not in (v, w):
                        continue
                    u = (y if c == v else zero)
                    r = adj(self.g[v, i], y if c == w else zero)
                    a0 = sub(u, r)
                    L[k][j] += sum(f*g for f, g in zip(a0, d))
                    R[k][j] += sum(f*g for f, g in zip(a0, e))
        rows = [[Q(x) for x in l+r] for l, r in zip(L, R)]
        det = Q(1)
        for j in range(m):
            p = rows[j][j]
            assert p > 0
            det *= p
            rows[j] = [x/p for x in rows[j]]
            for k in range(m):
                t = rows[k][j]
                if j != k and t:
                    rows[k] = [x-t*y for x, y in zip(rows[k], rows[j])]
        assert det.denominator == 1
        trace = sum(rows[i][m+i] for i in range(m))/2
        return det, trace


def main():
    rng = Random(144507)
    failed = 0
    nonzero = 0
    for n in (2, 3, 4):
        for R in (1, 2, 3):
            s = Slab(2, R, n, rng)
            err, _ = s.sign_average()
            failed += err
            if n == 2:
                full, _ = s.pin(0)
                kept, first = s.pin(1)
                assert full <= 16**3*kept
                s.X = {e: neg(x) for e, x in s.X.items()}
                kept2, second = s.pin(1)
                assert kept2 == kept and first+second == 0
                nonzero += int(first != 0)
    assert failed > 40
    assert nonzero >= 1
    print(f"9 signed means, {failed} failed pointwise identities, "
          f"3 Schur comparisons, {nonzero} nonzero linear pin traces")


if __name__ == "__main__":
    main()
