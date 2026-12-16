"""Exact tests for pinched resolvents and bad plaquette stencils."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def resolvents(rng):
    count = failures = 0
    for d in range(2, 8):
        for _ in range(16):
            # X+tI=diag(x) with positive entries.  Embed a non-coordinate line.
            x = [Q(rng.randrange(1, 12)**2)+Q(1, 3) for i in range(d)]
            v = [Q(rng.randrange(1, 5)) for i in range(d)]
            norm = sum(a*a for a in v)
            gram = sum(a*a*b for a, b in zip(v, x))
            wrong = sum(a*a/b for a, b in zip(v, x))/norm**2
            for i in range(d):
                diag = v[i]**2/gram
                assert diag <= 1/x[i]
                failures += int(wrong*v[i]**2 > 1/x[i])
                count += 1
            for _ in range(4):
                w = [Q(rng.randrange(-5, 6)) for i in range(d)]
                assert (sum(a*b for a, b in zip(v, w))**2/gram
                        <= sum(a*a/b for a, b in zip(w, x)))
    assert failures > 12
    return count, failures


def stencils():
    count = 0
    for R in range(1, 6):
        dims = (4, 4, R)
        dirs = range(3)

        def step(x, i, delta=1):
            y = list(x)
            y[i] = (y[i]+delta) % dims[i]
            return tuple(y)

        for x in product(*(range(e) for e in dims)):
            for i, j in product(dirs, repeat=2):
                if i == j:
                    continue
                y = step(x, j, -1)
                z = step(step(x, i), j, -1)
                face = {(y, i), (step(y, i), j), (step(y, j), i), (y, j)}
                crossed = {(x, i), (z, j), (y, j), (y, i)}
                assert crossed == face
                assert (x, i) in face and (z, j) in face
                count += 1
    return count


if __name__ == "__main__":
    n, f = resolvents(Random(98185))
    print(f"{n} resolvent diagonals, {f} invalid substituted diagonals, "
          f"{stencils()} mixed stencils")
