"""Independent finite exchange and tail controls for the Wilson surface entropy paper."""
from itertools import product
from math import log, fsum

def norm(w):
    z = sum(w.values())
    return {a: b / z for a, b in w.items()}

def kl(p, q):
    return fsum(v * log(v / q[k]) for k, v in p.items() if v)

def independent(p, q):
    return {(i, j): p[i] * q[j] for i in range(2) for j in range(2)}

grid = tuple(product(range(2), repeat=2))
count = 0
for weights in product((1, 2, 5), repeat=4):
    mu = norm(dict(zip(grid, weights)))
    for aa, bb in (((0, 1), (2, 1)), ((3, 0), (0, 4)), ((1, 1), (1, 1))):
        m = norm({i: mu[i] * aa[i[1]] for i in grid})
        n = norm({i: mu[i] * bb[i[0]] for i in grid})
        new = {i: 0.0 for i in grid}
        ex, assembly = [], []
        def error(w):
            i, j = w
            return log(mu[w] * mu[0,0] / (mu[i,0] * mu[0,j]))
        for x, y, z in product(grid, repeat=3):
            xp, yp, zp = (y[0], z[1]), (x[0], y[1]), (z[0], x[1])
            source = mu[x] * m[y] * n[z]
            target = mu[xp] * m[yp] * n[zp]
            assert bool(source) == bool(target)
            if source:
                new[xp] += source
                ex.append(source * log(source/target))
                assembly.append(source * (error(x)+error(y)+error(z)-error(xp)-error(yp)-error(zp)))
        assert abs(fsum(ex) - fsum(assembly)) < 2e-14
        assert kl(new, mu) <= fsum(ex) + 1e-14
        count += 1
    laws = ((0.05, 0.95), (0.75, 0.25))
    mean = tuple((a + b) / 2 for a, b in zip(*laws))
    lhs = fsum(kl(independent(p, q), mu) / 4 for p, q in product(laws, repeat=2))
    rhs = kl(independent(mean, mean), mu) + fsum(kl(dict(enumerate(p)), mean) for p in laws)
    assert abs(lhs - rhs) < 2e-14
    shared = fsum(kl(independent(p, p), mu) / 2 for p in laws)
    if weights == (1, 1, 1, 5):
        assert abs(lhs - shared) > 0.1
print(count, "exact support and floating KL controls, 81 tail identities, one shared-tail failure")
